#!/usr/bin/env python3
"""Check that the six nine-input tail slots can carry all cofactors."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import isqrt


LOWER_MAXIMUM = 64_680
FACTORS = ((), (), (2,), (3,), (2, 2), (5,), (2, 3), (7,), (2, 2, 2), (3, 3))


def can_pack(factors, capacities):
    if not factors:
        return True
    factor, *rest = factors
    for i, capacity in enumerate(capacities):
        if capacity < factor:
            break
        if i > 0 and capacities[i - 1] == capacity:
            continue
        remaining = capacities[:i] + (capacity // factor,) + capacities[i + 1:]
        if can_pack(rest, tuple(sorted(remaining, reverse=True))):
            return True
    return False


def six_slots(cofactors):
    bounds = []
    for cofactor in cofactors:
        upper = Fraction(10, max(cofactor, cofactors[2]) ** 2)
        bounds.extend((upper, min(upper, Fraction(1, cofactor))))
    bounds = tuple(sorted(bounds, reverse=True)[:6])
    factors = tuple(sorted((p for c in cofactors for p in FACTORS[c]), reverse=True))
    slot_caps = [
        [isqrt((LOWER_MAXIMUM * b.denominator) // (slot ** 2 * b.numerator))
         for slot in range(7, 13)]
        for b in bounds
    ]
    tried = set()
    for placement in permutations(range(6)):
        capacities = tuple(sorted((slot_caps[i][j] for i, j in enumerate(placement)), reverse=True))
        if capacities in tried:
            continue
        tried.add(capacities)
        if can_pack(factors, capacities):
            return True
    return False


def main():
    checked = 0
    for cofactors in combinations_with_replacement(range(1, 10), 9):
        if not six_slots(cofactors):
            raise SystemExit(f"Unpacked cofactors: {cofactors}")
        checked += 1
    print(f"{checked} cofactor multisets checked at M = {LOWER_MAXIMUM}")


if __name__ == "__main__":
    main()
