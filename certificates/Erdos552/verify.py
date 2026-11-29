"""Verify a collection of explicit C4 versus star Ramsey lower bounds."""
import gzip
import json
from math import isqrt
from pathlib import Path
import sys


def ceil_sqrt(n):
    return isqrt(n - 1) + 1


def boza_upper(n):
    """Parsons' bound and Boza's parity refinement (Theorem 5)."""
    m = ceil_sqrt(n)
    bound = n + ceil_sqrt(n - 1) + 1
    if n % 2 == 0 and m % 2 == 1:
        bound = min(bound, n + ceil_sqrt(n - m + 2) + 1)
    return bound


def verify(witness):
    n = witness["star_leaves"]
    order = witness["vertices"]
    if n < 2 or order < n:
        raise ValueError("Invalid graph or star order")
    rows = witness["upper_triangle"]
    if len(rows) != order:
        raise ValueError("Wrong number of vertex rows")
    adj = [set() for _ in range(order)]
    for u, row in enumerate(rows):
        if sorted(set(row)) != row or any(v <= u or v >= order for v in row):
            raise ValueError("Noncanonical edge list")
        for v in row:
            adj[u].add(v)
            adj[v].add(u)
    # Each unordered pair can be the endpoints of at most one path of length two.
    seen = {}
    for middle, neighbors in enumerate(adj):
        for u in neighbors:
            for v in neighbors:
                if v <= u:
                    continue
                if (u, v) in seen:
                    raise ValueError(f"Four-cycle: {u}, {middle}, {v}, {seen[u, v]}")
                seen[u, v] = middle
    minimum = min(map(len, adj))
    if order - 1 - minimum >= n:
        raise ValueError("The complement contains the forbidden star")
    return dict(n=n, order=order, edges=sum(map(len, adj)) // 2,
                minimum_degree=minimum, lower=order + 1, upper=boza_upper(n))


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("graphs.json.gz")
    with gzip.open(path, "rt") as src:
        witnesses = json.load(src)
    results = [verify(g) for g in witnesses]
    sizes = [r["n"] for r in results]
    if sizes != sorted(set(sizes)):
        raise ValueError("Repeated or unsorted star sizes")
    for r in results:
        if r["lower"]>r["upper"]:
            raise ValueError("A lower bound exceeds the published upper bound")
        print("{n}\t{order}\t{edges}\t{minimum_degree}\t{lower}\t{upper}".format(**r))
