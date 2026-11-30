"""Enumerate the quotient weights from the symmetric conference matrix of order ten."""
import json
from itertools import combinations, permutations
from pathlib import Path

SIZE = 10
COORDINATES = [None] + [(i, j) for i in range(3) for j in range(3)]


def conference_entry(i, j):
    if i == j:
        return 0
    if 0 in (i, j):
        return 1
    x, y = COORDINATES[i], COORDINATES[j]
    return -1 if x[0] == y[0] or x[1] == y[1] else 1


CONFERENCE = [[conference_entry(i, j) for j in range(SIZE)] for i in range(SIZE)]
assert all(sum(CONFERENCE[i][k] * CONFERENCE[j][k] for k in range(SIZE)) == 9 * (i == j)
           for i in range(SIZE) for j in range(SIZE))


def signed_inner_product(x, y):
    i, j = abs(x) - 1, abs(y) - 1
    return (1 if x * y > 0 else -1) * (3 if i == j else CONFERENCE[i][j])


def symmetries():
    """Return the signed permutations preserving the ten-line Gram matrix."""
    for pivot in range(SIZE):
        signs = [CONFERENCE[pivot][i] if i != pivot else 1 for i in range(SIZE)]
        others = [i for i in range(SIZE) if i != pivot]
        triangles = [
            set(triple) for triple in combinations(others, 3)
            if all(signs[i] * signs[j] * CONFERENCE[i][j] == -1
                   for i, j in combinations(triple, 2))
        ]
        assert len(triangles) == 6
        rows = [t for t in triangles if t == triangles[0] or not (t & triangles[0])]
        cols = [t for t in triangles if t not in rows]
        assert len(rows) == len(cols) == 3
        for row_perm in permutations(rows):
            for col_perm in permutations(cols):
                for swapped in (False, True):
                    table = []
                    for coordinate in COORDINATES:
                        if coordinate is None:
                            image = pivot
                        else:
                            i, j = coordinate[::-1] if swapped else coordinate
                            image, = row_perm[i] & col_perm[j]
                        table.append(signs[image] * (image + 1))
                    yield table
                    yield [-j for j in table]


def matchings(numbers):
    if not numbers:
        yield ()
        return
    first = numbers[0]
    for partner in numbers[1:]:
        remaining = [j for j in numbers[1:] if j != partner]
        for completion in matchings(remaining):
            yield ((-partner, -first, first, partner),) + completion


def external_groups():
    possibilities = []
    for group in combinations(range(1, SIZE + 1), 4):
        root = group[0]
        signed = (root,) + tuple(
            j if signed_inner_product(root, j) == -1 else -j for j in group[1:]
        )
        if all(signed_inner_product(i, j) == -1 for i, j in combinations(signed, 2)):
            possibilities.extend((signed, tuple(-j for j in signed)))
    return possibilities


def external_choices(count, start, chosen, signed_counts, possibilities):
    if len(chosen) == count:
        if all(number == 2 for number in signed_counts.values()):
            yield chosen, sorted(set(range(1, SIZE + 1)) - {abs(i) for i in signed_counts})
        return
    empty_slots = 4 * (count - len(chosen) - 1)
    for index in range(start, len(possibilities)):
        group = possibilities[index]
        if any(signed_counts.get(i, 0) == 2 or -i in signed_counts for i in group):
            continue
        next_counts = signed_counts.copy()
        for i in group:
            next_counts[i] = next_counts.get(i, 0) + 1
        if len(next_counts) > 2 * count or sum(v == 1 for v in next_counts.values()) > empty_slots:
            continue
        yield from external_choices(count, index, chosen + (group,), next_counts, possibilities)


def quotient(groups):
    large = sum(groups, ())
    matrix = [[
        0 if i == j else (signed_inner_product(x, y) + (3 if i // 4 == j // 4 else 1)) // 2
        for j, y in enumerate(large)
    ] for i, x in enumerate(large)]
    for i, row in enumerate(matrix):
        assert set(row) <= {0, 1, 2}
        assert row.count(2) == 1
        assert all(sum(row[4 * group:4 * (group + 1)]) == (3 if i // 4 == group else 2)
                   for group in range(5))
        assert all(sum(row[k] * matrix[j][k] for k in range(20)) ==
                   (13 if i == j else 4 if i // 4 == j // 4 else 6)
                   for j in range(20))
    return matrix


def normalize(groups):
    return tuple(sorted(tuple(sorted(group)) for group in groups))


def main():
    automorphisms = list(symmetries())
    assert len({tuple(a) for a in automorphisms}) == 1440
    assert all(signed_inner_product(a[i], a[j]) == signed_inner_product(i + 1, j + 1)
               for a in automorphisms for i in range(SIZE) for j in range(SIZE))
    choices = external_groups()
    found = []
    seen = set()
    for external_count in (0, 2, 3, 4, 5):
        old = len(found)
        raw_count = 0
        for external, unused in external_choices(external_count, 0, (), {}, choices):
            for internal in matchings(unused):
                raw_count += 1
                groups = normalize(external + internal)
                if groups in seen:
                    continue
                found.append({"groups": groups, "matrix": quotient(groups)})
                for transformation in automorphisms:
                    seen.add(normalize([
                        tuple((1 if i > 0 else -1) * transformation[abs(i) - 1] for i in g)
                        for g in groups
                    ]))
        print(external_count, raw_count, len(found) - old, flush=True)
    Path("hexagon-quotients.json").write_text(json.dumps(found, indent=2) + "\n")


if __name__ == "__main__":
    main()
