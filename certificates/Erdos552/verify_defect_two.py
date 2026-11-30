"""Check the integer arithmetic in DefectTwo.md with the Python standard library."""

from itertools import combinations
from math import gcd, isqrt
from pathlib import Path


# The orders whose real cyclotomic norm is a square, with the norm as value.
EXPECTED_SQUARE_NORMS = {
    6: {6: 4},
    8: {2: 9},
    10: {4: 9},
    12: {1: 9},
    14: {},
    16: {3: 16},
    18: {6: 16},
    20: {},
    22: {},
    24: {2: 25},
    26: {4: 25},
    28: {1: 25},
    30: {},
    32: {},
}


def exact_square_root(value):
    root = isqrt(value)
    return root if root * root == value else None


def square_norms(degree):
    order_bound = degree * (degree - 1) + 3
    x = degree - 1
    previous, current = 2, x
    primitive_products = [1] * (order_bound + 1)
    result = {}
    for order in range(1, order_bound + 1):
        product = current - 2
        for divisor in range(1, order):
            if order % divisor == 0:
                product, remainder = divmod(product, primitive_products[divisor])
                if remainder:
                    raise ValueError((degree, order, divisor, remainder))
        primitive_products[order] = product
        norm = product if order <= 2 else exact_square_root(product)
        if norm is None:
            raise ValueError((degree, order, product))
        if exact_square_root(norm) is not None:
            result[order] = norm
        previous, current = current, x * current - previous
    return result


def verify_lower_bound_83():
    order, minimum_degree = 92, 9
    neighbors = [set() for _ in range(order)]
    for line in Path(__file__).with_name("lower_bound_83.edges").read_text().splitlines():
        u, v = map(int, line.split())
        if not (0 <= u < v < order) or v in neighbors[u]:
            raise ValueError(f"invalid edge {u} {v}")
        neighbors[u].add(v)
        neighbors[v].add(u)
    if min(map(len, neighbors)) != minimum_degree:
        raise ValueError("unexpected minimum degree")
    for u, v in combinations(range(order), 2):
        if len(neighbors[u] & neighbors[v]) > 1:
            raise ValueError(f"four-cycle through {u} and {v}")


def main():
    verify_lower_bound_83()
    print("n=83: verified the 92-vertex, minimum-degree-nine lower-bound witness")
    for degree, expected in EXPECTED_SQUARE_NORMS.items():
        norms = square_norms(degree)
        if norms != expected:
            raise ValueError((degree, norms, expected))
        if any(order not in {1, 2, 3, 4, 6} for order in norms):
            raise ValueError(f"nonrational deficiency eigenvalue at degree {degree}")
        divisor = 0
        for order, norm in norms.items():
            root = isqrt(norm)
            # The nonconstant rational cycle eigenvalues except -2 each
            # have even total multiplicity. The 2-eigenspace is special
            # because one dimension belongs to the constant vector.
            if order in {3, 4, 6}:
                root *= 2
            divisor = gcd(divisor, root)
        if divisor == 0 or degree % divisor:
            star_leaves = (degree - 1) ** 2 + 2
            print(f"n={star_leaves}: upper bound {star_leaves + degree}")
        else:
            print(f"k={degree}: trace divisibility alone permits this degree")


if __name__ == "__main__":
    main()
