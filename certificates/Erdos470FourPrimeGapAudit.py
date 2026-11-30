"""Check the four-prime gap construction using a sieve on arithmetic progressions."""

from argparse import ArgumentParser
from heapq import merge
from itertools import combinations
from math import isqrt, prod
import json


FACTORS = (3, 5, 7, 11, 547, 1291)
SEED = prod(FACTORS)


def divisor_sums(divisors):
    covered = [(0, 0)]
    for divisor in divisors:
        shifted = ((a + divisor, b + divisor) for a, b in covered)
        joined = []
        for a, b in merge(covered, shifted):
            if joined and a <= joined[-1][1] + 1:
                joined[-1] = joined[-1][0], max(b, joined[-1][1])
            else:
                joined.append((a, b))
        covered = joined
    return covered


def small_primes(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = b"\0" * ((limit - start) // p + 1)
    return [p for p, mark in enumerate(flags) if mark]


def offsets(seed, total):
    t = total - seed
    divisors = [1]
    for p in FACTORS:
        divisors += [p * d for d in divisors]
    proper = sorted(d for d in divisors if d < seed)
    assert sum(proper) == t
    assert divisor_sums(proper) == [(0, 1), (3, t - 3), (t - 1, t)]
    full = divisor_sums(sorted(divisors))
    holes = [n for (_, b), (a, _) in zip(full, full[1:]) for n in range(b + 1, a)]
    assert all(x % 12 != 6 for x in holes)
    odd_holes = sorted((n - seed for n in holes if n % 2), reverse=True)
    assert odd_holes == [2, -2, -4, -8]
    return sorted((top - mid, top - bottom, top, (6 - seed - top) % 12)
                  for top, mid, bottom in combinations(odd_holes, 3))


def profile(seed, shard, shards):
    total = prod(p + 1 for p in FACTORS)
    assert seed == 815634435 and total == 2 * seed - 6 and seed % 12 == 3
    cap = (8 * seed - 1) // 6
    factors_for_sieve = small_primes(isqrt(cap + 10))
    assert all(p in factors_for_sieve for p in FACTORS)
    filters = [(p, pow(12, -1, p)) for p in factors_for_sieve if p >= 5]
    results = []
    for a, b, j, residue in offsets(seed, total):
        first = seed + 1 + (residue - seed - 1) % 12
        length = (cap - first) // 12 + 1
        start, finish = length * shard // shards, length * (shard + 1) // shards
        origin = first + 12 * start
        n = finish - start
        marked = bytearray(b"\1") * n
        for q, inverse in filters:
            for shift in (0, a, b):
                index = (-(origin + shift) * inverse) % q
                if index < n:
                    marked[index::q] = b"\0" * ((n - 1 - index) // q + 1)
        candidates = []
        triplets = eligible = 0
        for i, flag in enumerate(marked):
            if not flag:
                continue
            triplets += 1
            p = origin + 12 * i
            target = p + seed + j
            if not total < target < 2 * p:
                continue
            eligible += 1
            ps = (p, p + a, p + b)
            core = seed * prod(ps)
            sigma = total * prod(q + 1 for q in ps)
            deficiency = 2 * core - sigma
            assert deficiency > 0

            def allowed(q):
                return q > p + b and q % 2 == 1 and (
                    q > target or ((a, b) == (4, 6) and q == p + 10)
                )

            q, rem = divmod(sigma - target, deficiency)
            if rem == 0 and allowed(q):
                candidates.append((ps, q, 1, target))
            q = sigma // deficiency + 1
            if allowed(q) and (q - 1) * deficiency < sigma:
                excess = sigma - q * deficiency
                exponent = 1
                while excess < target:
                    excess = q * excess + sigma
                    exponent += 1
                if excess == target:
                    candidates.append((ps, q, exponent, target))
        results.append({"shape": [a, b, j, residue], "range": [start, finish], "origin": origin,
                        "triplets": triplets, "eligible": eligible, "candidates": candidates})
    return {"seed": seed, "shard": shard, "shards": shards, "results": results}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("shard", type=int)
    parser.add_argument("shards", type=int)
    config = parser.parse_args()
    if not 0 <= config.shard < config.shards:
        parser.error("shard index must be in range")
    print(json.dumps(profile(SEED, config.shard, config.shards), sort_keys=True))
