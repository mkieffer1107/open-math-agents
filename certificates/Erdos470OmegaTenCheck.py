"""Check Ω=10 patterns coprime to 3 with at least eight distinct bases."""

from argparse import ArgumentParser
from itertools import combinations
import json

from Erdos470MultiplicityCheck import PatternRun


def cases():
    for length in (8, 9, 10):
        for cuts in combinations(range(1, 10), length - 1):
            ends = (0, *cuts, 10)
            yield tuple(b - a for a, b in zip(ends, ends[1:]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=int, help='Run one case by its zero-based index')
    args = parser.parse_args()
    work = tuple(cases())
    assert len(work) == 46
    if args.case is not None and not 0 <= args.case < len(work):
        parser.error('Case index must be between 0 and 45')
    indices = range(len(work)) if args.case is None else (args.case,)
    for index in indices:
        exponents = work[index]
        run = PatternRun('omega10', least_prime=5)
        run.visit_pattern([], 1, 1, [1], exponents)
        print(json.dumps(dict(case=index, exponents=exponents, least_prime=5,
                              counts=run.stats, unresolved=run.leftovers)), flush=True)
        if run.leftovers:
            raise SystemExit(1)


if __name__ == '__main__':
    main()
