#!/usr/bin/env python3
"""Check which profiles need two free cofactors at M = 30,000."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import isqrt

from verify_cofactors import FACTORS, can_pack


def fits(cofactors, first, bounds):
    if first >= 4:
        bounds = bounds[:-1] + (min(bounds[-1], Fraction(10, first**2)),)
    remainder = list(cofactors)
    remainder.remove(first)
    factors = tuple(sorted((p for c in remainder for p in FACTORS[c]), reverse=True))
    slot_caps = [
        [isqrt((30000 * bound.denominator) // (slot * slot * bound.numerator))
         for slot in range(7, 13)]
        for bound in bounds
    ]
    seen = set()
    for placement in permutations(range(6)):
        caps = tuple(sorted((slot_caps[i][slot] for i, slot in enumerate(placement)), reverse=True))
        if caps not in seen:
            if can_pack(factors, caps):
                return True
            seen.add(caps)
    return False


def main():
    exceptions = set()
    checked = 0
    for cofactors in combinations_with_replacement(range(1, 10), 9):
        bounds = []
        for cofactor in cofactors:
            upper = Fraction(10, max(cofactor, cofactors[2]) ** 2)
            bounds.extend((upper, min(upper, Fraction(1, cofactor))))
        bounds = tuple(sorted(bounds, reverse=True)[:6])
        if not any(fits(cofactors, first, bounds) for first in sorted(set(cofactors), reverse=True)):
            exceptions.add(cofactors)
        checked += 1
    expected = {(1,) * (9 - count) + (7,) * count for count in (4, 5, 6, 9)}
    if exceptions != expected:
        raise SystemExit(f"Unexpected profiles: {sorted(exceptions)}")
    print(f"Checked {checked} profiles, with the four cofactor-7 exceptions")


if __name__ == "__main__":
    main()
