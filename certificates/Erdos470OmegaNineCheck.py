"""Replay the finite exponent-pattern and prime-prefix checks at Ω=9."""

from argparse import ArgumentParser
from itertools import combinations, count, islice
from math import isqrt, prod
import json

from Erdos470MultiplicityCheck import PatternRun


SQUAREFREE = (1,) * 9
TRAILING_SQUARES = ((1,) * 7 + (2,), (1,) * 6 + (2, 1))


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def cases():
    for length in range(3, 9):
        for dividers in combinations(range(1, 9), length - 1):
            ends = (0, *dividers, 9)
            exponents = tuple(b - a for a, b in zip(ends, ends[1:]))
            if exponents not in TRAILING_SQUARES:
                yield exponents, ()

    # For the exceptional exponent patterns, the supplied proof forces the
    # smallest prime to be 3. These four inequalities bound the early prefixes.
    assert 4 * 23**8 < 2 * 3 * 22**8
    assert 4 * 6 * 37**7 < 2 * 3 * 5 * 36**7
    assert 4 * 8 * 29**7 < 2 * 3 * 7 * 28**7
    assert 4 * 12 * 23**7 < 2 * 3 * 11 * 22**7
    early = [(3, p) for p in (13, 17, 19)]
    for p, thirds in ((5, (11, 13, 17, 19, 23, 29, 31)),
                      (7, (11, 13, 17, 19, 23)), (11, (13, 17, 19))):
        early.extend((3, p, q) for q in thirds)
    for exponents in (SQUAREFREE, *TRAILING_SQUARES):
        for prefix in early:
            yield exponents, prefix

    # The other possible prefixes start with 1155 and have fifth prime >=1153.
    # Their limiting abundance bound requires p < 10*1155/6 = 1925.
    for p in range(1153, 1925, 2):
        if not prime(p):
            continue
        prefix = (3, 5, 7, 11, p)
        least = tuple(islice((q for q in count(p, 2) if prime(q)), 5))
        if 2304 * prod(q + 1 for q in least) > 2310 * prod(least):
            yield SQUAREFREE, prefix
        num, den = 2304 * prod(q + 1 for q in least[:4]), 2310 * prod(least[:4])
        if num * (p*p + p + 1) > den * (p*p + p):
            for exponents in TRAILING_SQUARES:
                yield exponents, prefix


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=int, help='Run one case by its zero-based index')
    parser.add_argument('--list', action='store_true', help='List cases without running them')
    args = parser.parse_args()
    work = tuple(cases())
    if args.case is not None and not 0 <= args.case < len(work):
        parser.error(f'Case index must be between 0 and {len(work)-1}')
    indices = range(len(work)) if args.case is None else (args.case,)
    for index in indices:
        exponents, prefix = work[index]
        report = dict(case=index, exponents=exponents, prefix=prefix)
        if not args.list:
            run = PatternRun('omega9', prefix=prefix)
            run.visit_pattern([], 1, 1, [1], exponents)
            report.update(counts=run.stats, unresolved=run.leftovers)
        print(json.dumps(report), flush=True)
        if report.get('unresolved'):
            raise SystemExit(1)


if __name__ == '__main__':
    main()
