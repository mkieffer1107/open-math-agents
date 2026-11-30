"""Prove a uniform high-prime cutoff for nine inputs, assuming bounds through seven."""
from functools import lru_cache
from itertools import combinations
from math import lcm, prod


@lru_cache(maxsize=None)
def divisors(n):
    if n == 1:
        return (1,)
    for prime in (2, 3, 5, 7, 11):
        if n % prime == 0:
            power = 1
            remaining = n
            while remaining % prime == 0:
                power *= prime
                remaining //= prime
            divs = divisors(remaining)
            result = []
            while power:
                result.extend(power * d for d in divs)
                power //= prime
            return tuple(sorted(result))
    raise ValueError("A cofactor has an unexpected prime")


@lru_cache(maxsize=None)
def least_cutoff(n, slot):
    if slot == 12:
        return 12 * n, (n,)
    choices = []
    for d in divisors(n):
        cutoff, tail = least_cutoff(n // d, slot + 1)
        choices.append((max(slot * d, cutoff), (d,) + tail))
    return min(choices)


def grouped_primes(largest_cofactor):
    costs = (0, 1, 2, 4, 5, 6, 8, 9)
    cutoffs = []
    for d in range(2, 10):
        earlier = costs[9 - d]
        first_slot = earlier + d + 1
        worst = 0
        count = 0
        for cofactors in combinations(range(1, largest_cofactor + 1), d):
            count += 1
            total = prod(cofactors)
            best = None
            for credit in divisors(lcm(*cofactors)):
                cutoff, placement = least_cutoff(total // credit, first_slot)
                repair_cutoff = (earlier + 1) * credit if earlier else 0
                score = max(repair_cutoff, cutoff)
                if best is None or score < best[0]:
                    best = score, credit, placement
            score, credit, placement = best
            assert credit * prod(placement) == total
            assert lcm(*cofactors) % credit == 0
            assert not earlier or (earlier + 1) * credit <= score
            assert all((first_slot + i) * value <= score for i, value in enumerate(placement))
            worst = max(worst, score)
        print(f"{d} occurrences: {count} subsets, common cutoff {worst}")
        cutoffs.append(worst)
    return max(cutoffs)


def exceptional_smooth_inputs():
    split_cutoffs = {}
    for a in range(2, 1452):
        remainder = a
        for p in (2, 3, 5, 7, 11):
            while remainder % p == 0:
                remainder //= p
        if remainder == 1:
            split_cutoffs[a] = min(max(10 * d, 11 * (a // d)) for d in divisors(a))
    last_bad = 143
    for m in range(144, 1452):
        bad = [a for a, cutoff in split_cutoffs.items() if a <= m and cutoff > m]
        if len(bad) > 7:
            last_bad = m
    return last_bad + 1


if __name__ == "__main__":
    print("Prime greater than one twelfth of the maximum:")
    group = grouped_primes(11)
    private = exceptional_smooth_inputs()
    print("Cutoff for at most seven unsplittable smooth inputs:", private)
    print("All-shift high-prime exclusion, including private primes:", max(group, private, 144))
    print("Prime greater than one tenth of the maximum:")
    split_group = grouped_primes(9)
    print("Cutoff for removing the eight-input assumption:", max(split_group, private, 144))
