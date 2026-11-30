#!/usr/bin/env python3
"""Check the small multigraph lemma in ../FiniteNine.md."""

from functools import lru_cache


def degrees_for(total, remaining):
    if remaining == 0:
        if total == 0:
            yield ()
        return
    for degree in range(3, total - 3 * (remaining - 1) + 1):
        for later in degrees_for(total - degree, remaining - 1):
            yield (degree,) + later


def graphs(degrees, small):
    size = len(degrees)
    pairs = [(u, v) for u in range(small) for v in range(u, size)]
    last = [max(i for i, pair in enumerate(pairs) if v in pair) for v in range(size)]
    remaining = list(degrees)
    multiplicities = [0] * len(pairs)

    def fill(i):
        if i == len(pairs):
            yield tuple(multiplicities)
            return
        u, v = pairs[i]
        cap = remaining[u] // 2 if u == v else min(remaining[u], remaining[v])
        for count in range(cap + 1):
            remaining[u] -= count
            remaining[v] -= count
            if all(last[w] != i or remaining[w] == 0 for w in (u, v)):
                multiplicities[i] = count
                yield from fill(i + 1)
            remaining[u] += count
            remaining[v] += count

    for multiplicity in fill(0):
        neighbors = [set() for _ in degrees]
        for (u, v), count in zip(pairs, multiplicity):
            if count and u != v:
                neighbors[u].add(v)
                neighbors[v].add(u)
        reached = {0}
        frontier = [0]
        while frontier:
            v = frontier.pop()
            new = neighbors[v] - reached
            frontier.extend(new)
            reached.update(new)
        if len(reached) == size:
            capacities = []
            for u, v in pairs:
                dominating_counts = (count for (x, y), count in zip(pairs, multiplicity)
                                     if x >= u and y >= v)
                capacities.append((u, v, max(int(v < small), max(dominating_counts))))
            yield tuple(capacities)


def can_pair(degrees, capacities, target):
    @lru_cache(maxsize=None)
    def search(used, left):
        if left == 0:
            return True
        for u, v, capacity in capacities:
            if u == v:
                if used[u] > 1:
                    continue
                limit = min(left, capacity, (degrees[u] - used[u]) // 2)
            else:
                if used[u] and used[v]:
                    continue
                limit = min(left, capacity, degrees[u] - used[u], degrees[v] - used[v])
            for count in range(limit, 0, -1):
                next_used = list(used)
                next_used[u] += count
                next_used[v] += count
                if search(tuple(next_used), left - count):
                    return True
        return False

    found = search((0,) * len(degrees), target)
    search.cache_clear()
    return found


def main():
    total = 0
    for edges in (2, 3, 4, 5, 6, 7, 9):
        target = (2 * edges + 2) // 3
        checked = 0
        for vertices in range(1, 2 * edges // 3 + 1):
            for small in range(1, vertices + 1):
                for degrees in degrees_for(2 * edges, vertices):
                    for capacities in graphs(degrees, small):
                        if not can_pair(degrees, capacities, target):
                            raise SystemExit(f"Counterexample: {edges=}, {small=}, {degrees=}, {capacities=}")
                        checked += 1
        total += checked
        print(f"{edges} edges: {checked} connected multigraphs checked", flush=True)
    print(f"Total: {total} connected multigraphs checked")


if __name__ == "__main__":
    main()
