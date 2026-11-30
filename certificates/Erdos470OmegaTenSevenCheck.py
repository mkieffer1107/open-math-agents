"""Replay the Ω=10 exclusion for seven distinct odd primes starting at 3."""

from argparse import ArgumentParser
from itertools import combinations, count, islice
from math import isqrt, prod
import json

from Erdos470MultiplicityCheck import PatternRun
from Erdos470SquarefreeCheck import subset_intervals


def cases():
    for cuts in combinations(range(1, 10), 6):
        edges = (0, *cuts, 10)
        yield tuple(b - a for a, b in zip(edges, edges[1:]))


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def check_small_band(n, total, bound):
    divisors = [d for d in range(1, n) if n % d == 0]
    assert sum(divisors) == total
    reached = 1
    for d in divisors:
        reached |= reached << d
    mask = (1 << (total - 2 * bound + 1)) - 1
    assert ((reached >> bound) & mask) == mask
    small = [j for j in range(bound + 1) if (reached >> j) & 1]
    assert small[0] == 0 and small[-1] == bound
    assert all(b - a <= 2 for a, b in zip(small, small[1:]))
    assert all((reached >> e) & 1 for e in range(6, bound, 12))


def check_band_seeds():
    check_small_band(315, 309, 3)
    check_small_band(1155, 1149, 3)
    check_small_band(2475, 2361, 23)
    least = tuple(islice((p for p in count(1145, 2) if prime(p)), 3))
    assert least == (1151, 1153, 1163)
    assert 2304 * prod(least) <= 2310 * prod(p - 1 for p in least)
    for p in range(43, 174, 2):
        if prime(p):
            q, rem = divmod(4836 * (p + 1) + 6, 114 * p - 4836)
            assert rem or q <= p or not prime(q)


def band_proves_completion(primes):
    if len(primes) == 4:
        if primes == [(3, 1), (5, 1), (7, 1), (11, 1)]:
            return True
        return primes[:3] == [(3, 2), (5, 1), (7, 1)] and primes[3][0] <= 304
    return (len(primes) == 5 and primes[:3] == [(3, 2), (5, 2), (11, 1)]
            and primes[3][1] == primes[4][1] == 1)


def band_proves_final_pair(m, s, divisors, last_prime):
    d = 2 * m - s
    upper = (4 * m - 1) // d
    lower = max(last_prime + 1, s // d + 1)
    if upper - lower < 100000 or m % 6 != 3 or s % 12:
        return False
    total = s - m
    sums = subset_intervals([x for x in divisors if x != m])
    for lo, hi in sums:
        if 2 * lo <= total <= 2 * hi:
            bound = max(3, lo, total - hi)
            break
    else:
        return False
    if (bound > 512 or 2 * upper + 2 * bound > total + 1
            or 3 * (total + 1 - 2 * bound) < 2 * m or m + 2 * bound > 4 * total + 1):
        return False
    small = [(a, b) for a, b in sums if a <= bound]
    if small[-1][1] < bound or any(a - previous > 2
                                  for (_, previous), (a, _) in zip(small, small[1:])):
        return False
    return all(any(a <= e <= b for a, b in small) for e in range(6, bound, 12))


class SevenRun(PatternRun):
    def visit_pattern(self, primes, m, s, divisors, exponents):
        if band_proves_completion(primes):
            self.stats['band_prefixes'] += 1
            return
        if len(exponents) == 2 and band_proves_final_pair(m, s, divisors, primes[-1][0]):
            self.stats['final_pair_bands'] += 1
            return
        super().visit_pattern(primes, m, s, divisors, exponents)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=int, help='Run one case by its zero-based index')
    args = parser.parse_args()
    check_band_seeds()
    work = tuple(cases())
    assert len(work) == 84
    if args.case is not None and not 0 <= args.case < len(work):
        parser.error('Case index must be between 0 and 83')
    indices = range(len(work)) if args.case is None else (args.case,)
    for index in indices:
        exponents = work[index]
        run = SevenRun('omega10', prefix=(3,))
        run.visit_pattern([], 1, 1, [1], exponents)
        print(json.dumps(dict(case=index, exponents=exponents, prefix=[3],
                              counts=run.stats, unresolved=run.leftovers)), flush=True)
        if run.leftovers:
            raise SystemExit(1)


if __name__ == '__main__':
    main()
