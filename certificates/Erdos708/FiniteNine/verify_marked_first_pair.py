#!/usr/bin/env python3
"""Check first batches that leave a copy of at least one marked endpoint."""

from functools import lru_cache

from verify_first_pair import connected_multigraphs, degrees_for


def works(degrees, pairs, small, target):
    def steps(used, left, u, v, capacity):
        if u == v:
            if used[u] > 1:
                return
            room = (degrees[u] - used[u]) // 2
        else:
            if used[u] and used[v]:
                return
            room = min(degrees[u] - used[u], degrees[v] - used[v])
        for count in range(min(left, capacity, room), 0, -1):
            next_used = list(used)
            next_used[u] += count
            next_used[v] += count
            yield tuple(next_used), left - count

    @lru_cache(maxsize=None)
    def search(used, left, a, b):
        if used[a] == degrees[a] and used[b] == degrees[b]:
            return False
        if left == 0:
            return True
        for u, v, capacity, _ in pairs:
            if any(search(new, rest, a, b) for new, rest in steps(used, left, u, v, capacity)):
                return True
        return False

    zero = (0,) * len(degrees)
    for a, b, capacity, count in pairs:
        if count and b < small and not any(search(new, rest, a, b)
                                           for new, rest in steps(zero, target, a, b, capacity)):
            search.cache_clear()
            return False
    search.cache_clear()
    return True


def main():
    total = 0
    for edges, target in ((3, 2), (4, 3), (5, 3), (6, 4), (7, 4), (9, 6)):
        checked = 0
        for vertices in range(1, 2 * edges // 3 + 1):
            for small in range(1, vertices + 1):
                for degrees in degrees_for(2 * edges, vertices):
                    for pairs in connected_multigraphs(degrees, small):
                        if not works(degrees, pairs, small, target):
                            raise SystemExit(f"Failed marked-first-pair test: {edges=}, {small=}, {degrees=}, {pairs=}")
                        checked += 1
        print(f"{edges} edges: {checked} graphs checked", flush=True)
        total += checked
    print(f"Total: {total} marked-first-pair graphs checked")


if __name__ == "__main__":
    main()
