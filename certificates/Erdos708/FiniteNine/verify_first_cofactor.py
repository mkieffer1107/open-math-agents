#!/usr/bin/env python3
"""Check six-slot cofactor packing after paying one input cofactor."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import isqrt

from verify_cofactors import FACTORS, can_pack


MINIMUM_MAXIMUM = 36_000


def capacities_for(cofactors):
    bounds = []
    for cofactor in cofactors:
        upper = Fraction(10, max(cofactor, cofactors[2]) ** 2)
        bounds.extend((upper, min(upper, Fraction(1, cofactor))))
    bounds = sorted(bounds, reverse=True)[:6]
    slot_caps = [
        [isqrt((MINIMUM_MAXIMUM * bound.denominator) // (slot * slot * bound.numerator))
         for slot in range(7, 13)]
        for bound in bounds
    ]
    capacities = set()
    for placement in permutations(range(6)):
        caps = tuple(sorted((slot_caps[i][slot] for i, slot in enumerate(placement)), reverse=True))
        capacities.add(caps)
    return tuple(sorted(capacities, reverse=True))


def packs(target, capacities):
    digits = tuple(sorted((p for factor in target for p in FACTORS[factor]), reverse=True))
    return any(can_pack(digits, caps) for caps in capacities)


def main():
    checked = 0
    need_first = 0
    for cofactors in combinations_with_replacement(range(1, 10), 9):
        capacities = capacities_for(cofactors)
        if not packs(cofactors, capacities):
            need_first += 1
            for chosen in sorted(set(cofactors), reverse=True):
                remaining = list(cofactors)
                remaining.remove(chosen)
                if packs(remaining, capacities):
                    break
            else:
                raise SystemExit(f"No first cofactor works for {cofactors}")
        checked += 1
    print(f"Checked {checked} cofactor multisets at M = {MINIMUM_MAXIMUM}, {need_first} needed the first batch")


if __name__ == "__main__":
    main()
