"""Replay the deficient-core searches with Python's exact unsigned-free arithmetic."""

from argparse import ArgumentParser
from math import isqrt, prod
import json


SEEDS = {315: ((3, 2), (5, 1), (7, 1)), 1155: ((3, 1), (5, 1), (7, 1), (11, 1))}


def prime(n):
    return n == 2 or n >= 3 and n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def sigma(factors):
    return prod(sum(p**i for i in range(e + 1)) for p, e in factors)


def subset_sum(factors, limit):
    divisors = [1]
    for p, exponent in factors:
        divisors = [d * p**a for d in divisors for a in range(exponent + 1) if d * p**a <= limit]
    reached = 1
    mask = (1 << (limit + 1)) - 1
    for divisor in sorted(divisors):
        reached = (reached | reached << divisor) & mask
    return reached


def check_band_constants(seed):
    s = sigma(SEEDS[seed])
    assert prod(p**a for p, a in SEEDS[seed]) == seed and s == 2 * seed - 6
    t = s - seed
    assert subset_sum(SEEDS[seed], t) == ((1 << (t + 1)) - 1) ^ (1 << 2) ^ (1 << (t - 2))
    pmax, qmax = (14 * seed - 1) // 6, (12 * seed - 1) // 5
    assert qmax < 2 * (s + 1) and 3 * (qmax - s - 1) <= s + 3
    assert qmax - s - 1 <= t - 5
    hmax = 6 + max(6, (pmax - s + 6) // 2)
    assert hmax <= t - 3
    low = hmax * pmax + 3 * (qmax - s - 1) + 3
    product_min, product_max = (s + 1) * (s + 3), pmax * qmax
    assert low < product_min
    assert 2 * low <= s + t * (s + 3) - 6 * pmax + 1
    assert product_max + 2 * low <= s * (2 * s + 5) + 1
    first_gap = max(6, qmax - s)
    second_gap = 2 * product_max - s * (1 + pmax + qmax)
    rmax = (10 * seed - 1) // 4
    assert rmax * first_gap + 8 * product_min <= t * product_min
    assert rmax * second_gap + 8 * product_max <= t * product_max
    assert first_gap <= product_min and second_gap <= product_max
    assert 4 * seed + 8 <= (s + 2) * t and t >= 16 and 2 * t >= seed
    gap, band = max(first_gap, second_gap), 4 * product_max
    assert 4 * seed * (s + 1)**6 > max(8 * gap, band) * (s + 2) * (s + 3)
    return s


def run(seed, shard, shards):
    s = check_band_constants(seed)
    primes = [p for p in range(s + 1, 8 * seed + 100, 2) if prime(p)]
    offsets = range(next(i for i, p in enumerate(primes) if p > 4 * seed))
    suffix = {
        remaining: [
            (prod(p + 1 for p in primes[i:i + remaining - 1]) * primes[i + remaining - 1],
             prod(primes[i:i + remaining - 1]) * (primes[i + remaining - 1] - 1))
            for i in offsets
        ]
        for remaining in range(2, 8)
    }
    prefixes = [0] * 7
    closings = squarefree_hits = repeated_hits = prime_hits = 0
    viable_first = []
    witnesses = []
    terminal_prime_checks = []

    def verify(tail, q, exponent, excess):
        nonlocal squarefree_hits, repeated_hits, prime_hits
        if exponent == 1:
            squarefree_hits += 1
        else:
            repeated_hits += 1
        if not prime(q):
            return
        prime_hits += 1
        factors = SEEDS[seed] + tuple((p, 1) for p in tail) + ((q, exponent),)
        n = prod(p**a for p, a in factors)
        assert sigma(factors) - 2 * n == excess < n
        covered = bool(subset_sum(factors, excess) >> excess & 1)
        case = (tail, q, exponent, excess, covered)
        terminal_prime_checks.append(case)
        if not covered:
            witnesses.append(case)

    def close(tail, m, total):
        nonlocal closings
        closings += 1
        d = 2 * m - total
        bound = 4 * tail[0] * tail[1]
        assert d > bound
        greatest = (total - 1) // d
        q = (greatest - 1) | 1
        if q > tail[-1]:
            excess = total - d * q
            if 0 < excess <= bound:
                verify(tail, q, 1, excess)
        q = total // d + 1
        if q <= tail[-1] or q % 2 == 0 or (q - 1) * d >= total:
            return
        exponent = 1
        excess = total - d * q
        while excess < 0:
            excess = q * excess + total
            exponent += 1
        if 0 < excess <= bound:
            verify(tail, q, exponent, excess)

    def search(start, tail, m, total):
        length = len(tail)
        if length:
            prefixes[length] += 1
        for i in range(start, offsets.stop):
            p = primes[i]
            numerator, denominator = suffix[7 - length][i]
            if total * numerator <= 2 * m * denominator:
                break
            if length == 0:
                viable_first.append(p)
                if i % shards != shard:
                    continue
            next_tail, next_m, next_total = tail + (p,), m * p, total * (p + 1)
            if length == 5:
                close(next_tail, next_m, next_total)
            else:
                search(i + 1, next_tail, next_m, next_total)

    search(0, (), seed, s)
    return {
        "seed": seed, "shard": shard, "shards": shards, "viable_first": viable_first,
        "prefixes": prefixes, "closings": closings, "squarefree_hits": squarefree_hits,
        "repeated_hits": repeated_hits, "prime_hits": prime_hits,
        "terminal_prime_checks": terminal_prime_checks, "witnesses": witnesses,
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=SEEDS)
    parser.add_argument("shard", type=int)
    parser.add_argument("shards", type=int)
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards:
        parser.error("shard index must be in range")
    result = run(args.seed, args.shard, args.shards)
    print(json.dumps(result, sort_keys=True))
    raise SystemExit(bool(result["witnesses"]))
