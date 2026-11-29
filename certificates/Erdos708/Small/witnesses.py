"""Construct and independently verify small semiprime interval covers."""

from collections import Counter
from itertools import combinations
import json
from math import prod


def valuation(x, p):
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def witness(n):
    if n == 1:
        small, large, products = [101], [], [(101, 101)]
    elif n == 3:
        small, large = [101, 103], [137]
        products = list(combinations(small + large, 2))
    else:
        s = (n + 1) // 2
        small, large = [101, 103, 107, 109, 113][:s], [137, 139]
        products = [(p, q) for p in small for q in large]
        if len(products) > n:
            products.pop(0)
    P = small + large
    demands = Counter(p for pair in products for p in pair)
    inputs = sorted(p * q for p, q in products)
    assert len(set(inputs)) == n
    size = max(inputs)
    half_width = (size - 1) // 2
    centre, modulus = 0, 1
    for p in P:
        if p in small:
            m, target = p**3, p * p - p
        else:
            m, target = p**2, p * (p - 1) // 2
        centre += modulus * ((target - centre) * pow(modulus, -1, m) % m)
        modulus *= m
    assert centre > half_width
    positive = set(range(-half_width, half_width + 1))
    assert len(positive) == size
    support = {p: [] for p in P}
    square = {}
    for offset in sorted(positive):
        nonzero = [(p, valuation(centre + offset, p)) for p in P if (centre + offset) % p == 0]
        if offset == 0:
            assert nonzero == [(p, 1) for p in P]
            continue
        assert len(nonzero) <= 1
        if nonzero:
            p, e = nonzero[0]
            if e == 1:
                support[p].append(offset)
            else:
                assert p in small and e == 2 and p not in square
                square[p] = offset
    q = sum(demands[p] >= 2 for p in small)
    h = sum(demands[p] >= 3 for p in small)
    omit, use = 2*n-q, 2*n-(len(P)-1+h)
    with_centre = use < omit
    chosen = {0} if with_centre else set()
    for p in P:
        need = demands[p] - int(with_centre)
        if p in square and need >= 2:
            chosen.add(square[p])
            need -= 2
        chosen.update(support[p][:need])
    lower = min(omit, use)
    assert len(chosen) == lower
    assert prod(centre + off for off in chosen) % prod(inputs) == 0
    return dict(n=n, small=small, large=large, inputs=inputs, centre=centre, length=size,
                required=lower, sites=sorted(chosen))


if __name__ == '__main__':
    print(json.dumps([witness(n) for n in range(1,11)], indent=2))
