"""Verify the finite checks for the fourth prime in the squarefree Ω=9 case."""

from itertools import product
from math import isqrt, prod
import json


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def proper_sums(primes):
    number = prod(primes)
    divisors = [prod(fs) for fs in product(*((1, p) for p in primes))]
    bits = 1
    for divisor in divisors:
        if divisor < number:
            bits |= bits << divisor
    return bits, sum(divisors) - number


def check_band(primes, bound):
    bits, total = proper_sums(primes)
    band = (1 << (total - 2 * bound + 1)) - 1
    assert (bits >> bound) & band == band
    small_sums = [x for x in range(bound + 1) if (bits >> x) & 1]
    assert small_sums[0] == 0 and small_sums[-1] == bound
    assert all(b - a <= 2 for a, b in zip(small_sums, small_sums[1:]))
    assert all((bits >> excess) & 1 for excess in range(6, bound, 12))


def check_deficiency(fourth):
    m = 105 * fourth
    s = 192 * (fourth + 1)
    d = 2 * m - s
    assert d >= 42
    count = 0
    lower = max(fourth + 2, (s // d + 1) | 1)
    upper = (10 * m - 1) // d
    for p in range(lower, upper + 1, 2):
        if not prime(p):
            continue
        count += 1
        sigma = s * (p + 1)
        deficiency = d * p - s
        assert deficiency > 6

        # A sixth prime u giving deficiency 6 is forced by one linear equation.
        u, remainder = divmod(sigma + 6, deficiency)
        assert remainder or u <= p or not prime(u)

        # For two new primes u < v the product identity bounds u and forces v.
        value = sigma * (sigma + deficiency) + 6 * deficiency
        lower_u = max(p + 2, (sigma // deficiency + 1) | 1)
        upper_u = (sigma + isqrt(value - 1)) // deficiency
        for u in range(lower_u, upper_u + 1, 2):
            factor = deficiency * u - sigma
            quotient, remainder = divmod(value, factor)
            if remainder:
                continue
            v, remainder = divmod(quotient + sigma, deficiency)
            assert remainder or v <= u or not prime(u) or not prime(v)
    return count


def main():
    first_three = (3, 5, 7)
    upper_support = first_three + (59, 61, 67, 71, 73, 79)
    assert prod(p + 1 for p in upper_support) <= 2 * prod(upper_support)
    report = []
    for fourth in range(13, 59, 2):
        if not prime(fourth):
            continue
        bound = 108 if fourth == 37 else 86
        check_band(first_three + (fourth,), bound)
        report.append(dict(fourth=fourth, bound=bound,
                           fifth_positions=check_deficiency(fourth)))
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
