"""Check the symmetric incidence source and the resulting 134-vertex witness."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path


def mathon_incidence(point, block):
    i, a, b = point
    j, c, d = block
    kind = (j - i) % 5
    if kind == 0:
        return a == c
    if kind == 1:
        return False
    if kind == 2:
        return (b + d) % 3 == 0
    if kind == 3:
        return (b + a - d + c) % 3 == 0
    return (b - a - d - c - 1) % 3 == 0


def main():
    here = Path(__file__).resolve().parent
    incidence = (here / "star123-135-incidence.txt").read_text().splitlines()
    assert len(incidence) == 135, "expected 135 rows"
    assert all(len(row) == 135 and set(row) <= {"0", "1"} for row in incidence)
    rows = [{j for j, bit in enumerate(row) if bit == "1"} for row in incidence]
    assert all(len(row) == 12 for row in rows), "incidence row count must be 12"
    assert all((i in rows[j]) == (j in rows[i]) for i, j in combinations(range(135), 2))

    # Each cell of the 45-by-45 quotient is empty or a 3-by-3 permutation matrix.
    quotient = [set() for _ in range(45)]
    for i, j in product(range(45), repeat=2):
        block = [rows[3*i + k] & set(range(3*j, 3*j + 3)) for k in range(3)]
        if any(block):
            assert [len(row) for row in block] == [1, 1, 1]
            assert len(set().union(*block)) == 3
            quotient[j].add(i)
    locations = tuple(product(range(5), range(3), range(3)))
    published_columns = [frozenset(i for i, point in enumerate(locations)
                                   if mathon_incidence(point, block)) for block in locations]
    assert Counter(map(frozenset, quotient)) == Counter(published_columns)

    # Distinct fibers share one common neighbor, and same-fiber pairs share none.
    for i, j in combinations(range(135), 2):
        assert len(rows[i] & rows[j]) == int(i // 3 != j // 3)

    absolute = {i for i, row in enumerate(rows) if i in row}
    assert len(absolute) == 24
    assert all(len(rows[i] & absolute) == 1 for i in absolute)
    adjacent_to_absolute = set().union(*(rows[i] - {i} for i in absolute))
    eligible_nonabsolute = set(range(135)) - absolute - adjacent_to_absolute
    assert len(eligible_nonabsolute) == 9
    removed = min(eligible_nonabsolute)
    kept = [i for i in range(135) if i != removed]
    relabel = {old: i for i, old in enumerate(kept)}
    edges = [(relabel[i], relabel[j]) for i in kept for j in sorted(rows[i])
             if i < j and j != removed]
    expected = "".join("{} {}\n".format(i, j) for i, j in edges)
    assert (here / "star123-134.edges").read_text() == expected, "edge list differs from puncture"

    simple = [set() for _ in kept]
    for i, j in edges:
        simple[i].add(j)
        simple[j].add(i)
    degrees = Counter(map(len, simple))
    assert degrees == {11: 36, 12: 98}
    assert len(edges) == 786
    assert max(len(first & second) for first, second in combinations(simple, 2)) == 1
    print("Verified 135-point symmetric incidence matrix with 24 absolute points.")
    print("Deleted vertex {} and obtained 134 vertices, 786 edges, and degrees {}."
          .format(removed, dict(sorted(degrees.items()))))
    print("Maximum common-neighbor count is one.")


if __name__ == "__main__":
    main()
