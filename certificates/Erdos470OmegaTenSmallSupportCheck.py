"""Replay the Ω=10 exclusion for odd integers with at most six prime bases."""

from argparse import ArgumentParser
from itertools import combinations
from math import prod
import json

from Erdos470MultiplicityCheck import PatternRun


def cases():
    for length in range(3, 7):
        for cuts in combinations(range(1, 10), length - 1):
            ends = (0, *cuts, 10)
            yield tuple(b - a for a, b in zip(ends, ends[1:]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=int, help='Run one case by its zero-based index')
    args = parser.parse_args()
    first_six = (5, 7, 11, 13, 17, 19)
    assert prod(first_six) < 2 * prod(p - 1 for p in first_six)
    assert 3 * 5 < 2 * 2 * 4
    work = tuple(cases())
    assert len(work) == 372
    if args.case is not None and not 0 <= args.case < len(work):
        parser.error('Case index must be between 0 and 371')
    indices = range(len(work)) if args.case is None else (args.case,)
    for index in indices:
        exponents = work[index]
        run = PatternRun('omega10', prefix=(3,))
        run.visit_pattern([], 1, 1, [1], exponents)
        print(json.dumps(dict(case=index, exponents=exponents, prefix=[3],
                              counts=run.stats, unresolved=run.leftovers)), flush=True)
        if run.leftovers:
            raise SystemExit(1)


if __name__ == '__main__':
    main()
