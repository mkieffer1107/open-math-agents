"""Independent rational-endpoint audit for the dense interval-cover estimate."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import product
import sys


def endpoints(left, right):
    scale = 100_000
    growth = Fraction(101, 100)
    lower, upper = [], []
    for j in range(100):
        lo, hi = left * growth**j, right / growth**j
        if lo >= right:
            break
        lower.append(int(lo * scale))
        upper.append(-int(-hi * scale // 1))
    return lower, upper


def verify(mass):
    scale = 100_000
    bounds = [Fraction(0), Fraction(33, 100), Fraction(1, 2), Fraction(1)]
    bins = [endpoints(a, b) for a, b in zip(bounds, bounds[1:])]
    best = None
    quota = mass - 2
    for a, b in product(range(len(bins[0][0]) + 1), range(len(bins[1][0]) + 1)):
        c = quota - a - b
        if not 0 <= c <= len(bins[2][0]):
            continue
        sizes = (a, b, c)
        lo = sorted(x for count, (lower, _) in zip(sizes, bins) for x in lower[:count])
        hi = sorted(x for count, (_, upper) in zip(sizes, bins) for x in upper[:count])
        pairs = sum(quota - bisect_right(lo, scale - x) for x in lo)
        triples = sum(bisect_left(hi, scale - x - y) for x in hi for y in hi)
        s = Fraction(mass, 100)
        value = s - s*s/2 + Fraction(pairs, 2*100**2) + (1-s/4)*Fraction(triples, 6*100**3)
        if best is None or value < best:
            best = value
    if best is None:
        raise ValueError('no quantile allocation')
    return best


if __name__ == '__main__':
    if len(sys.argv) == 2 and sys.argv[1] != 'collect':
        mass = int(sys.argv[1])
        if not 80 <= mass < 100:
            raise SystemExit('mass must be an integer from 80 through 99')
        print(mass, verify(mass))
    else:
        if len(sys.argv) == 2:
            rows = [line.split() for line in sys.stdin if line.strip()]
            values = {int(m): Fraction(value) for m, value in rows}
            if len(rows) != 20 or set(values) != set(range(80, 100)):
                raise ValueError('expected one result from each of the twenty masses')
        else:
            values = {m: verify(m) for m in range(80, 100)}
        deletion = sum(max(Fraction(), (value - Fraction(100, 201))/m)
                       for m, value in values.items())
        if deletion <= Fraction(1, 201):
            raise ValueError('insufficient deletion fraction')
        print('deletion fraction', deletion)
