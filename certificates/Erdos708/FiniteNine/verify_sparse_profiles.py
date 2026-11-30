#!/usr/bin/env python3
"""Check all nine-input tail profiles down to M = 31,360."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import isqrt

from verify_cofactors import FACTORS, can_pack


def capacities_for(cofactors):
    bounds = []
    for cofactor in cofactors:
        upper = Fraction(10, max(cofactor, cofactors[2]) ** 2)
        bounds.extend((upper, min(upper, Fraction(1, cofactor))))
    bounds = sorted(bounds, reverse=True)[:6]
    slot_caps = [
        [isqrt((31360 * bound.denominator) // (slot * slot * bound.numerator))
         for slot in range(7, 13)]
        for bound in bounds
    ]
    return {tuple(sorted((slot_caps[i][slot] for i, slot in enumerate(placement)), reverse=True))
            for placement in permutations(range(6))}


def packs_after_first(cofactors):
    capacities = sorted(capacities_for(cofactors), reverse=True)
    for first in sorted(set(cofactors), reverse=True):
        remaining = list(cofactors)
        remaining.remove(first)
        digits = tuple(sorted((p for factor in remaining for p in FACTORS[factor]), reverse=True))
        if any(can_pack(digits, caps) for caps in capacities):
            return True
    return False


def main():
    checked = 0
    sparse = 0
    for cofactors in combinations_with_replacement(range(1, 10), 9):
        checked += 1
        if not packs_after_first(cofactors):
            if cofactors.count(9) <= 3:
                raise SystemExit(f"Uncovered admissible cofactor profile {cofactors}")
            print(f"Excluded by cofactor-9 multiplicity: {cofactors}")
            sparse += 1
    print(f"Checked {checked} cofactor profiles, with {sparse} exclusions by multiplicity")


if __name__ == "__main__":
    main()
