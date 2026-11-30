"""Construct and verify interval covers for products of k primes (Python 3.9+).

Run the file for the deterministic test suite, or pass --example for the
complete list of selected sites in the sharp 35-input example.
"""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain, combinations, combinations_with_replacement
from math import ceil, comb, gcd, isqrt, prod
from random import Random


def ceiling_ratio(num, den):
    return -(-num // den)


def layers(factors):
    return [(p, i + 1) for p, exp in Counter(factors).items() for i in range(exp)]


def independent_anchors(family):
    """Vandermonde circuits over a prime field; distinct labels stay distinct."""
    field = 1000000007
    ground = sorted(set(chain.from_iterable(map(layers, family))))
    label = {coord: i + 1 for i, coord in enumerate(ground)}
    assert len(ground) < field
    k = len(family[0])
    basis = {}
    anchors = []
    for factors in family:
        points = [label[coord] for coord in layers(factors)]
        row = [0] * (len(ground) + 1)
        for t in points:
            delta = prod(t - u for u in points if u != t)
            row[t] = pow(delta, -1, field)
        for degree in range(k - 1):
            assert sum(pow(t, degree, field) * row[t] for t in points) % field == 0
        for pivot in sorted(basis):
            coeff = row[pivot]
            if coeff:
                row = [(a - coeff * b) % field for a, b in zip(row, basis[pivot])]
        pivot = next((i for i, a in enumerate(row) if a), None)
        if pivot is not None:
            scale = pow(row[pivot], -1, field)
            basis[pivot] = [scale * a % field for a in row]
            anchors.append(factors)
    assert comb(len(anchors) + k - 1, k) >= len(family)
    return anchors


def packet_weights(untouched, width):
    """Use cyclic factor windows; on degree width+1 these are all cofactors."""
    counts = Counter()
    for factors in untouched:
        j = len(factors)
        if j == width + 1:
            for i in range(j):
                counts[factors[:i] + factors[i + 1:]] += 1
            continue
        for start in range(j):
            packet = tuple(sorted(factors[(start + i) % j] for i in range(width)))
            counts[packet] += 1
    weights = {d: Fraction(count, width) for d, count in counts.items()}
    totals = Counter(chain.from_iterable(untouched))
    for p, demand in totals.items():
        assert sum(w * d.count(p) for d, w in weights.items()) == demand
    return weights


def dependence(columns, primes):
    """An exact null vector of a list of more exponent columns than rows."""
    basis = {}
    ncols = len(columns)
    for index, column in enumerate(columns):
        row = list(map(Fraction, (column.count(p) for p in primes)))
        relation = [Fraction(i == index) for i in range(ncols)]
        for pivot in sorted(basis):
            coeff = row[pivot]
            if coeff:
                earlier, weights = basis[pivot]
                row = [a - coeff * b for a, b in zip(row, earlier)]
                relation = [a - coeff * b for a, b in zip(relation, weights)]
        pivot = next((i for i, a in enumerate(row) if a), None)
        if pivot is None:
            return relation
        scale = row[pivot]
        basis[pivot] = ([a / scale for a in row], [a / scale for a in relation])
    raise AssertionError("Expected a dependent set of exponent vectors")


def integral_cofactors(weights, primes):
    original = weights.copy()
    while True:
        columns = [d for d, weight in weights.items() if weight.denominator != 1]
        if len(columns) <= len(primes):
            break
        columns = columns[:len(primes) + 1]
        direction = dependence(columns, primes)
        steps = []
        for d, delta in zip(columns, direction):
            if delta:
                weight = weights[d]
                bound = ceil(weight) if delta > 0 else int(weight)
                steps.append((bound - weight) / delta)
        step = min(steps)
        assert step > 0
        for d, delta in zip(columns, direction):
            weights[d] += step * delta
    for p in primes:
        assert sum(w * d.count(p) for d, w in weights.items()) == sum(
            w * d.count(p) for d, w in original.items())
    assert all(0 <= w <= ceil(original[d]) for d, w in weights.items())
    return Counter({d: int(w) for d, w in weights.items() if int(w)})


def anchor_donors(family, anchors):
    if set(anchors).issubset(family):
        return set(anchors)
    donors = set()
    for p, needed in Counter(chain.from_iterable(anchors)).items():
        for factors in family:
            if p in factors:
                donors.add(factors)
                needed -= min(needed, factors.count(p))
                if needed == 0:
                    break
        assert needed == 0
    return donors


def cover(family, anchors, start, width=None):
    assert family and len(set(family)) == len(family)
    if width is None:
        width = len(family[0]) - 1
        assert all(len(d) == width + 1 for d in family)
    assert width >= 1 and all(d and tuple(sorted(d)) == d for d in family)
    assert all(len(d) == width + 1 for d in anchors)
    primes = sorted(set(chain.from_iterable(family)))
    length = max(map(prod, family))
    stop = start + length
    demand = Counter(chain.from_iterable(family))
    total = sum(demand.values())
    at_site = defaultdict(set)
    for factors in anchors:
        d = prod(factors)
        assert d <= length
        multiple = d * ceiling_ratio(start, d)
        assert start <= multiple < stop
        at_site[multiple].update(layers(factors))
    sites = set(at_site)
    credits = Counter(p for group in at_site.values() for p, _ in group)
    credited = sum(credits.values())
    assert credited >= len(anchors) + width * len(sites)
    assert all(credits[p] <= demand[p] for p in primes)
    donors = anchor_donors(family, anchors)
    untouched = set(family).difference(donors)
    weights = packet_weights(sorted(untouched), width)
    packets = integral_cofactors(weights, primes)
    remaining = demand.copy()
    remaining.subtract(credits)
    for packet, count in packets.items():
        remaining.subtract({p: e * count for p, e in Counter(packet).items()})
    assert all(count >= 0 for count in remaining.values())
    tail = sorted(remaining.elements())
    for i in range(0, len(tail), width):
        part = tail[i:i + width]
        part.extend([primes[0]] * (width - len(part)))
        packets[tuple(sorted(part))] += 1
    assert sum(packets.values()) == ceiling_ratio(total - credited, width)

    large = [p for p in primes if p > isqrt(primes[-1])]
    modulus = prod(large)
    for packet, need in sorted(packets.items(), key=lambda item: -prod(item[0])):
        d = prod(packet)
        quotient = ceiling_ratio(start, d)
        while need:
            site = quotient * d
            if site >= stop:
                raise ValueError("The tested interval ran out of eligible multiples")
            if site not in sites and gcd(quotient, modulus) == 1:
                sites.add(site)
                need -= 1
            quotient += 1
    bound = ceiling_ratio(total - len(anchors), width)
    assert len(sites) <= bound
    assert all(start <= b < stop for b in sites)
    assert prod(sites) % prod(map(prod, family)) == 0
    return sorted(sites)


def complete_anchors(primes, k):
    base = primes[0]
    return [(base,) * k] + [(base,) * (k - i) + (p,) * i
                            for p in primes[1:] for i in range(1, k + 1)]


def sharp_example(primes, k):
    family = list(combinations_with_replacement(primes, k))
    anchors = complete_anchors(primes, k)
    length = primes[-1] ** k
    assert length < 2 * primes[0] ** k and length % 2 == 1
    # This simpler all-shift upper check bypasses the asymptotic threshold:
    # any packet has at least P multiples; fewer than bound sites obstruct it.
    bound = ceiling_ratio(k * len(family) - len(anchors), k - 1)
    assert primes[-1] >= bound
    center = prod(primes) ** k
    start = center - length // 2
    sites = cover(family, anchors, start)
    assert all(center % prod(d) == 0 and prod(d) > length // 2 for d in family)
    assert len(sites) == bound
    return {"k": k, "primes": primes, "inputs": len(family), "length": length,
            "center": center, "minimum": bound, "offsets": [b - center for b in sites]}


def two_group_example(lower, upper, k, squarefree=False):
    primes = lower + upper
    assert max(lower) < min(upper)
    assert all(p > 2 and all(p % d for d in range(2, isqrt(p) + 1)) for p in primes)
    products = combinations if squarefree else combinations_with_replacement
    family = [d for d in products(primes, k) if d[0] in lower]
    anchors = [d for d in complete_anchors(primes, k) if d[0] in lower]
    target = len(primes) * k - len(upper)
    assert len(anchors) == target - k + 1
    length = max(map(prod, family))
    bound = ceiling_ratio(k * len(family) - len(anchors), k - 1)
    assert length // (max(primes) ** (k - 1)) >= bound
    radius = length // 2
    center, modulus = 0, 1
    for p in primes:
        if p in lower:
            residue, period = p ** k, p ** (k + 1)
        else:
            residue, period = p ** (k - 1) * ((p - 1) // 2), p ** k
        step = (residue - center) * pow(modulus, -1, period) % period
        center += modulus * step
        modulus *= period
    center += modulus
    tokens = 0
    for p in primes:
        value = center
        while value % p == 0:
            tokens += 1
            value //= p
    assert tokens == target
    for d in combinations_with_replacement(primes, k):
        value = prod(d)
        phase = center % value
        if phase == 0:
            assert value > radius
        else:
            assert min(phase, value - phase) > radius
    sites = cover(family, anchors, center - radius)
    assert len(sites) == bound
    return {"k": k, "lower": lower, "upper": upper, "inputs": len(family),
            "length": length, "minimum": bound, "center": center,
            "offsets": [b - center for b in sites]}


def tests():
    rng = Random(708)
    prime_sets = ([1009, 1013, 1019, 1021, 1031], [2, 3, 5, 37, 101, 1031])
    trials = 0
    for primes in prime_sets:
        assert all(p > 1 and all(p % d for d in range(2, isqrt(p) + 1)) for p in primes)
        for k in range(2, 6):
            complete = list(combinations_with_replacement(primes, k))
            for size in sorted({1, 5, 13, len(complete) // 2, len(complete)}):
                family = sorted(rng.sample(complete[:-1], size - 1) + [complete[-1]])
                anchors = independent_anchors(family)
                for start in (1, 37, rng.randrange(1, 10 ** 30)):
                    cover(family, anchors, start)
                    trials += 1
    sharp = [sharp_example(prime_sets[0][:r], k)
             for r in range(2, 6) for k in range(2, 7)]
    two_group = [two_group_example(prime_sets[0][:r], [1103, 1109], k)
                 for r in range(2, 5) for k in range(2, 6)]
    print(f"Verified {trials} covers of varied input families, "
          f"{len(sharp)} one-group and {len(two_group)} two-group exact minima.")
    print("k=3, r=5 minimum:", sharp_example(prime_sets[0], 3)["minimum"])
    example = two_group_example(prime_sets[0][:3], [1103, 1109], 3)
    print("Triple products on three lower and two upper primes:",
          example["inputs"], "inputs,", example["minimum"], "sites.")
    example = two_group_example(prime_sets[0], [1091, 1093, 1097, 1103], 3, True)
    assert (example["inputs"], example["minimum"]) == (80, 110)
    print("Squarefree triple products on five lower and four upper primes:",
          example["inputs"], "inputs,", example["minimum"], "sites.")
    varied = 0
    for high in range(2, 6):
        for width in range(1, high):
            for primes in prime_sets:
                pool = [d for j in range(1, high + 1)
                        for d in combinations_with_replacement(primes, j)]
                maximum = (primes[-1],) * high
                for size in (5, 23, 49):
                    family = sorted(rng.sample([d for d in pool if d != maximum],
                                               min(size - 1, len(pool) - 1)) + [maximum])
                    possible = [d for d in family if len(d) == width + 1]
                    anchors = independent_anchors(possible) if possible else []
                    for start in (1, rng.randrange(1, 10 ** 30)):
                        cover(family, anchors, start, width)
                        varied += 1
    print(f"Verified {varied} mixed-degree covers with packet widths one through four.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", action="store_true")
    parser.add_argument("--two-group-example", action="store_true")
    parser.add_argument("--squarefree-example", action="store_true")
    args = parser.parse_args()
    if args.example:
        print(json.dumps(sharp_example([1009, 1013, 1019, 1021, 1031], 3), indent=2))
    elif args.two_group_example:
        print(json.dumps(two_group_example([1009, 1013, 1019], [1103, 1109], 3), indent=2))
    elif args.squarefree_example:
        print(json.dumps(two_group_example([1009, 1013, 1019, 1021, 1031],
                                          [1091, 1093, 1097, 1103], 3, True), indent=2))
    else:
        tests()
