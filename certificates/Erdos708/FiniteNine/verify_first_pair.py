#!/usr/bin/env python3
"""Check that any input pair can begin a full pairing sequence for its component."""

from functools import lru_cache

from verify_pairs import degrees_for


def connected_multigraphs(degrees, small):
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
        limit = remaining[u] // 2 if u == v else min(remaining[u], remaining[v])
        for count in range(limit + 1):
            remaining[u] -= count
            remaining[v] -= count
            if all(last[w] != i or remaining[w] == 0 for w in (u, v)):
                multiplicities[i] = count
                yield from fill(i + 1)
            remaining[u] += count
            remaining[v] += count

    for counts in fill(0):
        neighbors = [set() for _ in degrees]
        for (u, v), count in zip(pairs, counts):
            if count and u != v:
                neighbors[u].add(v)
                neighbors[v].add(u)
        seen = {0}
        pending = [0]
        while pending:
            v = pending.pop()
            new = neighbors[v] - seen
            pending.extend(new)
            seen.update(new)
        if len(seen) != size:
            continue
        capacitated_pairs = []
        for (u, v), original_count in zip(pairs, counts):
            dominating_counts = (count for (x, y), count in zip(pairs, counts)
                                 if x >= u and y >= v)
            capacity = max(int(v < small), max(dominating_counts))
            capacitated_pairs.append((u, v, capacity, original_count))
        yield capacitated_pairs


def all_first_pairs_work(degrees, pairs, target):
    def possible_batches(used, left, u, v, capacity):
        if u == v:
            if used[u] > 1:
                return
            room = (degrees[u] - used[u]) // 2
        else:
            if used[u] and used[v]:
                return
            room = min(degrees[u] - used[u], degrees[v] - used[v])
        for count in range(min(left, capacity, room), 0, -1):
            new = list(used)
            new[u] += count
            new[v] += count
            yield tuple(new), left - count

    @lru_cache(maxsize=None)
    def search(used, left):
        if left == 0:
            return True
        for u, v, capacity, _ in pairs:
            if any(search(new, rest) for new, rest in possible_batches(used, left, u, v, capacity)):
                return True
        return False

    zeros = (0,) * len(degrees)
    for u, v, capacity, original_count in pairs:
        if original_count and not any(search(new, rest)
                                      for new, rest in possible_batches(zeros, target, u, v, capacity)):
            search.cache_clear()
            return False
    search.cache_clear()
    return True


def main():
    total = 0
    for edges in (2, 3, 4, 5, 6, 7, 9):
        target = (2 * edges + 2) // 3
        checked = 0
        for vertices in range(1, 2 * edges // 3 + 1):
            for small in range(1, vertices + 1):
                for degrees in degrees_for(2 * edges, vertices):
                    for pairs in connected_multigraphs(degrees, small):
                        if not all_first_pairs_work(degrees, pairs, target):
                            raise SystemExit(f"Failed first-pair test: {edges=}, {small=}, {degrees=}, {pairs=}")
                        checked += 1
        print(f"{edges} edges: {checked} connected multigraphs checked", flush=True)
        total += checked
    print(f"Total: {total} connected multigraphs checked")


if __name__ == "__main__":
    main()
