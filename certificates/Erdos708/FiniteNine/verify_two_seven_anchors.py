#!/usr/bin/env python3
"""Check the first two cofactor-7 anchors for the four- and five-edge cases."""

from functools import lru_cache
from itertools import combinations

from verify_pairs import degrees_for


def shapes(degrees, small):
    size = len(degrees)
    pairs = [(u, v) for u in range(small) for v in range(u, size)]
    last = [max(i for i, pair in enumerate(pairs) if v in pair) for v in range(size)]
    remaining = list(degrees)
    counts = [0] * len(pairs)

    def fill(i):
        if i == len(pairs):
            # A loop counts twice in degree and once in input membership.
            if all(degrees[u] - count >= 3 for (u, v), count in zip(pairs, counts) if u == v):
                yield tuple(counts)
            return
        u, v = pairs[i]
        room = remaining[u] // 2 if u == v else min(remaining[u], remaining[v])
        cap = min(2 if v < small else 1, room)
        for multiplicity in range(cap + 1):
            remaining[u] -= multiplicity
            remaining[v] -= multiplicity
            if all(last[w] != i or remaining[w] == 0 for w in (u, v)):
                counts[i] = multiplicity
                yield from fill(i + 1)
            remaining[u] += multiplicity
            remaining[v] += multiplicity

    for multiplicity in fill(0):
        yield pairs, multiplicity


def can_finish(degrees, small, pairs, counts, high, big_limit):
    raw_caps = [7 if pair in high else int(counts[i] > 0 or pair[1] < small)
                for i, pair in enumerate(pairs)]
    capacities = [(u, v, max(cap for (x, y), cap in zip(pairs, raw_caps) if x >= u and y >= v))
                  for u, v in pairs]

    @lru_cache(maxsize=None)
    def search(used, left):
        if left == 0:
            return sum(degrees[i] - used[i] for i in range(small, len(degrees))) <= big_limit
        for u, v, capacity in capacities:
            if u == v:
                room = (degrees[u] - used[u]) // 2
                cheap = used[u] <= 1
            else:
                room = min(degrees[u] - used[u], degrees[v] - used[v])
                cheap = not used[u] or not used[v]
            for count in range(min(left, room, capacity), 0, -1):
                if not cheap and capacity < 6 - left + count:
                    continue
                new = list(used)
                new[u] += count
                new[v] += count
                if search(tuple(new), left - count):
                    return True
        return False

    result = False
    for pair_a, pair_b in combinations(sorted(high), 2):
        spent = [0] * len(degrees)
        for u, v in (pair_a, pair_b):
            spent[u] += 1
            spent[v] += 1
        if search(tuple(spent), 4):
            result = True
            break
    search.cache_clear()
    return result


def main():
    for high_count, big_limit in ((4, 4), (5, 3)):
        checked = 0
        for vertices in range(1, 7):
            for small in range(1, vertices + 1):
                for degrees in degrees_for(18, vertices):
                    for pairs, counts in shapes(degrees, small):
                        forced = {p for p, m in zip(pairs, counts) if m == 2}
                        optional = [p for p, m in zip(pairs, counts) if m == 1 and p[1] < small]
                        needed = high_count - len(forced)
                        if needed < 0 or needed > len(optional):
                            continue
                        for extra in combinations(optional, needed):
                            high = forced.union(extra)
                            if not can_finish(degrees, small, pairs, counts, high, big_limit):
                                raise SystemExit(f"Uncovered colored shape: {high_count=}, {small=}, {degrees=}, "
                                                 f"{pairs=}, {counts=}, {high=}")
                            checked += 1
        print(f"{high_count} cofactor-7 inputs: {checked} colored graphs passed", flush=True)


if __name__ == "__main__":
    main()
