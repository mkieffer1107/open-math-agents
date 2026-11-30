"""Check three-fold C4-free lifts over the 78 (45,12,3,3) graphs."""

from collections import Counter, deque
from hashlib import sha256
from itertools import combinations
from pathlib import Path


CATALOGUE = Path(__file__).with_name("coolsaet-degraer-spence-45-12-3-3.txt")
CATALOGUE_DIGEST = "68043007fc35e24c290be396d2554f55590dca5aff2f68d0316872c21a7ac22b"


def parities_equations(n, edge_index, paths, tree):
    equations = [1 << edge_index[tuple(sorted(e))] for e in tree]
    for x, y, centers in paths:
        masks = []
        for z in centers:
            a = edge_index[tuple(sorted((x, z)))]
            b = edge_index[tuple(sorted((z, y)))]
            masks.append((1 << a) | (1 << b))
        equations.extend((masks[0] ^ masks[1], masks[0] ^ masks[2]))
    basis = {}
    for row in equations:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    kernel = []
    for free in range(n):
        if free in basis:
            continue
        vector = 1 << free
        for pivot, row in sorted(basis.items()):
            if bin(row & vector).count("1") % 2:
                vector |= 1 << pivot
        kernel.append(vector)
    return kernel


def negate(row):
    return row[1], row[0]


def add(a, b):
    a1, a2 = a
    b1, b2 = b
    return (
        (a1 & ~(b1 | b2)) | (b1 & ~(a1 | a2)) | (a2 & b2),
        (a2 & ~(b1 | b2)) | (b2 & ~(a1 | a2)) | (a1 & b1),
    )


def offsets_system(edge_index, paths, tree, signs):
    basis = {}

    def add_equation(row):
        while row[0] | row[1]:
            pivot = (row[0] | row[1]).bit_length() - 1
            is_negative = bool(row[1] >> pivot & 1)
            if pivot not in basis:
                basis[pivot] = negate(row) if is_negative else row
                break
            known = basis[pivot]
            row = add(row, known if is_negative else negate(known))

    def directed_edge(x, y):
        index = edge_index[tuple(sorted((x, y)))]
        reverses = bool(signs >> index & 1)
        offset = (1 << index, 0) if x < y or reverses else (0, 1 << index)
        return reverses, offset

    for edge in tree:
        add_equation((1 << edge_index[tuple(sorted(edge))], 0))
    if signs:
        add_equation((signs & -signs, 0))
    tests = []
    for x, y, centers in paths:
        offsets = []
        for z in centers:
            _, first_offset = directed_edge(x, z)
            second_reverses, second_offset = directed_edge(z, y)
            offsets.append(add(negate(first_offset) if second_reverses else first_offset, second_offset))
        add_equation(add(add(offsets[0], offsets[1]), offsets[2]))
        tests.append(add(offsets[0], negate(offsets[1])))

    def residual(row):
        for pivot, known in ordered_basis:
            if row[0] >> pivot & 1:
                row = add(row, negate(known))
            elif row[1] >> pivot & 1:
                row = add(row, known)
        return row

    ordered_basis = sorted(basis.items(), reverse=True)
    residual_tests = {residual(row) for row in tests}
    if (0, 0) not in residual_tests:
        free = [i for i in range(len(edge_index)) if i not in basis]
        checkpoints = {i: [] for i in free}
        for row in residual_tests:
            checkpoints[(row[0] | row[1]).bit_length() - 1].append(row)

        def evaluate(row, assigned):
            total = 0
            for coefficient, mask in enumerate(row, 1):
                while mask:
                    bit = mask & -mask
                    mask ^= bit
                    total += coefficient * assigned[bit.bit_length() - 1]
            return total % 3

        def search(index, assigned):
            if index == len(free):
                return True
            edge = free[index]
            for value in range(3):
                assigned[edge] = value
                if all(evaluate(row, assigned) for row in checkpoints[edge]):
                    if search(index + 1, assigned):
                        return True
            return False

        if search(0, [0] * len(edge_index)):
            raise ValueError(f"found a feasible assignment of the {len(free)} free offsets")
    return len(edge_index) - len(basis), (0, 0) in residual_tests, len(residual_tests)


def main():
    catalogue = CATALOGUE.read_bytes()
    if sha256(catalogue).hexdigest() != CATALOGUE_DIGEST:
        raise ValueError("catalogue differs from the published matrix file used for the replay")
    rows = []
    for raw_line in catalogue.decode("ascii").splitlines():
        line = raw_line.strip()
        if len(line) == 45 and set(line) <= {"0", "1"}:
            rows.append(line)
    assert len(rows) == 78 * 45
    survivors = []
    for graph_id in range(78):
        matrix = rows[45 * graph_id:45 * (graph_id + 1)]
        assert all(row[i] == "0" and row.count("1") == 12 for i, row in enumerate(matrix))
        assert all(matrix[i][j] == matrix[j][i] for i, j in combinations(range(45), 2))
        neighbors = [{j for j, digit in enumerate(row) if digit == "1"} for row in matrix]
        paths = [(i, j, sorted(neighbors[i] & neighbors[j])) for i, j in combinations(range(45), 2)]
        assert all(len(centers) == 3 for _, _, centers in paths)
        queue, seen, tree = deque([0]), {0}, []
        while queue:
            x = queue.popleft()
            for y in sorted(neighbors[x] - seen):
                tree.append((x, y))
                seen.add(y)
                queue.append(y)
        assert len(seen) == 45
        edges = [(i, j) for i, j in combinations(range(45), 2) if j in neighbors[i]]
        edge_index = {edge: i for i, edge in enumerate(edges)}
        sign_kernel = parities_equations(len(edges), edge_index, paths, tree)
        sign_choices = [0]
        assert len(sign_kernel) == 1
        for vector in sign_kernel:
            sign_choices += [signs ^ vector for signs in sign_choices]
        counts = Counter()
        for signs in sign_choices:
            result = offsets_system(edge_index, paths, tree, signs)
            counts[result] += 1
            dimension, collision, _ = result
            if not collision:
                survivors.append((graph_id + 1, dimension))
        print(graph_id + 1, len(sign_kernel), dict(sorted(counts.items())), flush=True)
    if survivors != [(5, 12)]:
        raise ValueError(f"unexpected offset enumeration cases: {survivors}")
    print("No three-fold C4-free lift in the 78-graph catalogue.")


if __name__ == "__main__":
    main()
