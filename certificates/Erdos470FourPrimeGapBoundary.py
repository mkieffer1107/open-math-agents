"""Exact checks at and just below the deficiency-six seed."""

from itertools import combinations
from math import isqrt, prod
import json


def trial_divisor(n):
    if n % 2 == 0:
        return 2
    for p in range(3, isqrt(n) + 1, 2):
        if n % p == 0:
            return p
    return None


m = 815634435
s = 2 * m - 6
tested = {p: trial_divisor(p) for p in range(m - 10, m + 19, 2)}
primes = [p for p, divisor in tested.items() if divisor is None]
tested_prefixes = []
tiny_deficiencies = []
for u, v, r in combinations(primes, 3):
    if u >= m:
        continue
    deficiency = 2 * m * u * v * r - s * (u + 1) * (v + 1) * (r + 1)
    tested_prefixes.append(([u, v, r], deficiency))
    if 0 < deficiency <= 48:
        tiny_deficiencies.append(([u, v, r], deficiency))

gap_triplet = (m - 2, m + 4, m + 8)
gap_divisors = [tested[p] for p in gap_triplet]
positive_closings = []
if all(divisor is None for divisor in gap_divisors):
    sigma = s * prod(p + 1 for p in gap_triplet)
    deficiency = 2 * m * prod(gap_triplet) - sigma
    target = 2 * m
    assert deficiency > 0
    q, remainder = divmod(sigma - target, deficiency)
    if remainder == 0 and q > target and q % 2:
        positive_closings.append([q, 1])
    q = sigma // deficiency + 1
    if q > target and q % 2 and (q - 1) * deficiency < sigma:
        excess, exponent = sigma - q * deficiency, 1
        while excess < target:
            excess = q * excess + sigma
            exponent += 1
        if excess == target:
            positive_closings.append([q, exponent])

result = {
    "seed": m,
    "trial_divisors": tested,
    "prefixes": tested_prefixes,
    "tiny_positive_deficiencies": tiny_deficiencies,
    "gap_triplet": gap_triplet,
    "gap_triplet_trial_divisors": gap_divisors,
    "closing_candidates": positive_closings,
}
print(json.dumps(result, sort_keys=True))
raise SystemExit(bool(tiny_deficiencies or positive_closings))
