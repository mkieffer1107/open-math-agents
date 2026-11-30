"""Classify irreducible cubic factors allowed by a cubic leave at degree 12."""

from fractions import Fraction


def cubic_factors():
    # Strict outer enclosures for sqrt(8) and sqrt(14).
    lo, hi = Fraction(2828, 1000), Fraction(3742, 1000)
    assert lo * lo < 8 and hi * hi > 14

    for t in range(2, 5):
        for u in range(-20, -1):
            for v in range(23, 53):
                def polynomial(x):
                    return ((x - t) * x + u) * x + v

                def derivative(x):
                    return (3 * x - 2 * t) * x + u

                if polynomial(3) == 0 or polynomial(-3) == 0:
                    continue
                if not polynomial(-hi) < 0 < polynomial(-lo):
                    continue
                if polynomial(lo) <= 0 or polynomial(hi) <= 0:
                    continue
                if not derivative(lo) < 0 < derivative(hi):
                    continue
                discriminant = (t*t*u*u - 4*u**3 + 4*t**3*v
                                - 27*v*v - 18*t*u*v)
                if discriminant > 0:
                    yield t, u, v


if __name__ == "__main__":
    result = list(cubic_factors())
    assert result == [(4, -8, 34)]
    print(result)
