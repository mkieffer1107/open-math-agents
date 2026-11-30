"""Exact seven-prime search for the 315 core, with every exponent unrestricted."""

from bisect import bisect_left
from collections import Counter
from math import isqrt, prod
from sys import argv
import json


SEEDS = {315: ((3, 2), (5, 1), (7, 1)), 1155: ((3, 1), (5, 1), (7, 1), (11, 1))}


def low_sums(seed, bases, bound):
    divisors = [1]
    for p, a in SEEDS[seed]:
        divisors = [d * p**i for d in divisors for i in range(a + 1)]
    available = divisors + [d * p for d in divisors for p in bases if d * p <= bound]
    reached = 1
    mask = (1 << (bound + 1)) - 1
    for divisor in available:
        reached = (reached | reached << divisor) & mask
    return reached


def check(seed, bases):
    s = 2 * seed - 6
    p, r = bases[:2]
    d = r - p
    h = 6 + max((11 + d - 1) // d, (p - s + 5 + d - 1) // d)
    high = h * p + 3 * d + 2
    todo = [((1,) * 7, frozenset(range(7)))]
    bins = Counter()
    largest_exponent = 1
    while todo:
        bins["boxes"] += 1
        lower, free = todo.pop()
        largest_exponent = max(largest_exponent, max(lower))
        powers = [p**a for p, a in zip(bases, lower)]
        divisor_sums = [(p * power - 1) // (p - 1) for p, power in zip(bases, powers)]
        n = seed * prod(powers)
        sigma = s * prod(divisor_sums)
        excess = sigma - 2 * n
        if excess >= 0:
            bins["nondeficient"] += 1
            if 0 < excess <= high:
                bins["small_excess"] += 1
                if not (low_sums(seed, bases, high) >> excess & 1):
                    return {"witness": [bases, lower, excess], "counts": bins}
            continue
        upper_num = s * prod(p if k in free else divisor_sums[k] for k, p in enumerate(bases))
        upper_den = seed * prod(p - 1 if k in free else powers[k] for k, p in enumerate(bases))
        if upper_num <= 2 * upper_den:
            bins["deficient_limit"] += 1
            continue
        k = min(free, key=lambda k: powers[k] * bases[k])
        raised = lower[:k] + (lower[k] + 1,) + lower[k + 1:]
        todo.append((lower, free - {k}))
        todo.append((raised, free))
    return {"counts": bins, "largest_exponent": largest_exponent}


def search(shard, shards):
    m, s = 315, 624
    qcap = (s + 2)**2
    flags = bytearray(b"\1") * (qcap + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(qcap) + 1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((qcap - p*p) // p + 1)
    all_primes = [p for p, flag in enumerate(flags) if p > s and flag]
    cap_index = bisect_left(all_primes, 4 * m + 1)
    small = all_primes[:cap_index + 8]
    bounds = {r: [(prod(small[i:i+r]), prod(p-1 for p in small[i:i+r]))
                  for i in range(cap_index)] for r in range(2, 8)}

    counts = Counter()
    max_exponent = max_boxes = max_window = 0
    witnesses = []

    def extend(tail, j, current, sigma, saturated_den):
        nonlocal max_exponent, max_boxes, max_window
        remaining = 7 - len(tail)
        if remaining == 1:
            counts["six_prime_prefixes"] += 1
            p, r = tail[:2]
            d = r - p
            h = 6 + max((11 + d - 1) // d, (p - s + 5 + d - 1) // d)
            allowed_excess = h * p + 3 * d + 2
            deficiency = 2 * current - sigma
            lo = max(tail[-1] + 1, (sigma - allowed_excess + deficiency - 1) // deficiency)
            sat_deficiency = 2 * m * saturated_den - s * (current // m)
            hi = (2 * m * saturated_den - 1) // sat_deficiency
            if lo <= hi:
                counts["integer_positions"] += hi - lo + 1
                max_window = max(max_window, hi - lo + 1)
                prime_from, prime_to = bisect_left(all_primes, lo), bisect_left(all_primes, hi + 1)
                counts["prime_supports"] += prime_to - prime_from
                counts["eligible_six_prime_prefixes"] += prime_from < prime_to
                for index in range(prime_from, prime_to):
                    row = check(m, tail + (all_primes[index],))
                    counts.update(row["counts"])
                    if "witness" in row:
                        witnesses.append(row["witness"])
                    else:
                        max_exponent = max(max_exponent, row["largest_exponent"])
                    max_boxes = max(max_boxes, row["counts"]["boxes"])
            return
        lower = s * (current // m)
        for i in range(j, cap_index):
            num, den = bounds[remaining][i]
            if lower * num <= 2 * m * saturated_den * den:
                break
            if len(tail) == 1 and (j * cap_index + i) % shards != shard:
                continue
            p = small[i]
            extend(tail + (p,), i + 1, current * p, sigma * (p + 1), saturated_den * (p - 1))

    extend((), 0, m, s, 1)
    return {"seed": m, "shard": shard, "shards": shards, "counts": counts,
            "max_boxes": max_boxes, "max_exponent": max_exponent, "max_window": max_window,
            "witnesses": witnesses}


if __name__ == "__main__":
    shard, shards = map(int, argv[1:])
    if not 0 <= shard < shards:
        raise SystemExit(2)
    report = search(shard, shards)
    print(json.dumps(report, sort_keys=True))
    raise SystemExit(bool(report["witnesses"]))
