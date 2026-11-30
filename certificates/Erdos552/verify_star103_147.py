"""Check both finite lower colorings used by the cubic-leave argument."""
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path


def check(leaves, order, edges):
    rows = [0] * order
    size = 0
    for u, v in edges:
        if not 0 <= u < v < order or rows[u] & (1 << v):
            raise ValueError("invalid or repeated edge")
        rows[u] |= 1 << v
        rows[v] |= 1 << u
        size += 1
    degrees = Counter(row.bit_count() for row in rows)
    common = Counter((row & other).bit_count() for row, other in combinations(rows, 2))
    if max(common) > 1 or order - 1 - min(degrees) >= leaves:
        raise ValueError("the proposed coloring contains a forbidden pattern")
    return dict(leaves=leaves, vertices=order, edges=size, degrees=dict(degrees),
                common_neighbors=dict(common), max_blue_degree=order - 1 - min(degrees))


def main():
    here = Path(__file__).resolve().parent
    with (here / "lower_bound_103.edges").open() as source:
        print(json.dumps(check(103, 113, (map(int, line.split()) for line in source)), sort_keys=True))
    with gzip.open(here / "graphs.json.gz", "rt") as source:
        graph, = (item for item in json.load(source) if item["star_leaves"] == 147)
    if graph["vertices"] != 159 or len(graph["upper_triangle"]) != 159:
        raise ValueError("unexpected 147-leaf graph order")
    edges = ((u, v) for u, neighbors in enumerate(graph["upper_triangle"]) for v in neighbors)
    print(json.dumps(check(147, 159, edges), sort_keys=True))


if __name__ == "__main__":
    main()
