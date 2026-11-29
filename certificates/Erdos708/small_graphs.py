"""Verify capacities for two-tree pieces with at most nine savings.

Run with Python 3. The verifier enumerates all exceptional parameter tuples,
all compatible ordinary graphs, and checks an explicit forest in each graph.
"""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def piece_parameters():
    for u in range(10):
        for v in range(4, u + 2):
            for s in range(v + 1):
                for loops in range(s + 1):
                    for high in range(s - loops + 1):
                        a = loops + high
                        low = s - a
                        large = v - s
                        if 2 * (v - 1 + loops) + high > 2 * u:
                            continue
                        limit = min(3 * (v - 1) - 1, comb(v, 2),
                                    a * large + comb(a, 2) + 2 * low,
                                    3 * u - loops - s - a,
                                    (a * (v - 1) + 2 * low + s * large) // 2)
                        capacity = (2 * u + 3) ** 2 // 24
                        for e in range(max(2 * (v - 1), capacity - loops + 1), limit + 1):
                            yield u, v, s, loops, high, e


def tree_saving(v, s, loops, edges, order, degrees):
    parent = list(range(v))
    used = [0] * v
    forest_size = 0
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for i in order:
        x, y = edges[i]
        a, b = root(x), root(y)
        if a == b:
            continue
        parent[a] = b
        forest_size += 1
        used[x] += 1
        used[y] += 1
    return forest_size + loops + sum(degrees[x] - used[x] >= 2 for x in range(loops, s))


def verify_shape(u, v, s, loops, high, e):
    edges = [(x, y) for x in range(s) for y in range(x + 1, v)]
    checked = 0
    rng = Random(708)
    for missing in combinations(range(len(edges)), len(edges) - e):
        omitted = set(missing)
        graph = [edge for i, edge in enumerate(edges) if i not in omitted]
        degrees = Counter(x for edge in graph for x in edge)
        if any(degrees[x] < 2 for x in range(v)):
            continue
        if any(degrees[x] < 3 for x in range(loops, loops + high)):
            continue
        if any(degrees[x] != 2 for x in range(loops + high, s)):
            continue
        checked += 1
        order = list(range(e))
        for _ in range(128):
            if tree_saving(v, s, loops, graph, order, degrees) > u:
                break
            rng.shuffle(order)
        else:
            # Changing the trial orders only changes how soon a proof is found.
            # The fallback enumerates all spanning forests of size v-1.
            if not any(tree_saving(v, s, loops, graph, subset, degrees) > u
                       for subset in combinations(range(e), v - 1)):
                raise ValueError((u, v, s, loops, high, graph))
    return checked


if __name__ == "__main__":
    total = 0
    for shape in piece_parameters():
        count = verify_shape(*shape)
        total += count
        print(*shape, count, flush=True)
    print(f"Verified every exceptional tuple, covering {total} labelled graphs.")
