"""Enumerate the affine 6-cycle blocks by an exact CNF encoding."""

import json
import sys
from collections import deque
from itertools import combinations, product
from pathlib import Path


SMALL_OFFSETS = {
    (0, 1): 0, (0, 2): 0, (0, 3): 0, (0, 4): 0,
    (1, 2): 0, (3, 4): 0, (1, 3): 1, (2, 4): 1,
    (1, 4): 2, (2, 3): 2,
}


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, *clause):
        self.clauses.append(clause)

    def exactly_one(self, literals):
        self.add(*literals)
        for a, b in combinations(literals, 2):
            self.add(-a, -b)

    def any_of(self, literals):
        if not literals:
            return None
        if len(literals) == 1:
            return literals[0]
        out = self.new()
        self.add(-out, *literals)
        for literal in literals:
            self.add(-literal, out)
        return out

    def conjunction(self, left, right):
        if left == right:
            return left
        out = self.new()
        self.add(-out, left)
        self.add(-out, right)
        self.add(-left, -right, out)
        return out

    def write(self, path):
        with path.open("w") as stream:
            stream.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            stream.writelines(" ".join(map(str, clause)) + " 0\n" for clause in self.clauses)


def tree_edges(weights):
    seen, queue, tree = {0}, deque([0]), set()
    while queue:
        i = queue.popleft()
        for j, weight in enumerate(weights[i]):
            if weight and j not in seen:
                tree.add(tuple(sorted((i, j))))
                seen.add(j)
                queue.append(j)
    assert len(seen) == 20
    return tree


def build(weights):
    formula = Formula()
    edge_presence = {}
    options = {}
    internal_sign = [formula.new() for _ in range(5)]
    tree = tree_edges(weights)
    adjacency = [{j for j, b in enumerate(row) if b} for row in weights]

    for i, j in combinations(range(20), 2):
        if not weights[i][j]:
            continue
        same = i // 4 == j // 4
        fixed_offset = None if same else SMALL_OFFSETS[i // 4, j // 4]
        parities = (0,) if (i, j) in tree else (0, 1)
        slopes = (-1, 1) if same else (-1,)
        available = []
        for parity, slope, offset in product(parities, slopes, range(3)):
            if not same and (offset == fixed_offset) != (weights[i][j] == 2):
                continue
            variable = formula.new()
            available.append((variable, parity, slope, offset))
            if same:
                formula.add(-variable, internal_sign[i // 4] if slope == 1 else -internal_sign[i // 4])
        options[i, j] = (weights[i][j], available)
        formula.exactly_one([variable for variable, _, _, _ in available])
        for x, y, relative in product(range(3), range(3), (0, 1)):
            allowed = [
                variable for variable, parity, slope, offset in available
                if relative == parity and (((slope * x + offset) % 3 == y) == (weights[i][j] == 1))
            ]
            edge_presence[i, j, x, y, relative] = formula.any_of(allowed)

    def edge(i, j, x, y, t):
        if i > j:
            i, j, x, y = j, i, y, x
        return edge_presence.get((i, j, x, y, t))

    # Pair a large vertex whose parity is fixed to zero with all smaller fibers at once.
    for i, group, x, target in product(range(20), range(5), range(3), range(3)):
        small_path = i // 4 != group and target == (
            SMALL_OFFSETS[tuple(sorted((i // 4, group)))] - x
        ) % 3
        paths = [
            literal for u, relative in product(sorted(adjacency[i]), (0, 1)) if u // 4 == group
            for literal in [edge(i, u, x, target, relative)] if literal is not None
        ]
        if small_path:
            for literal in paths:
                formula.add(-literal)
        else:
            formula.exactly_one(paths)

    # Use the simultaneous parity involution to fix the source at parity zero.
    for i, j in combinations(range(20), 2):
        centers = sorted(adjacency[i] & adjacency[j])
        for x, y, target_parity in product(range(3), range(3), (0, 1)):
            small_path = i // 4 == j // 4 and x == y
            paths = []
            for u, middle, middle_parity in product(centers, range(3), (0, 1)):
                left = edge(i, u, x, middle, middle_parity)
                right = edge(u, j, middle, y, middle_parity ^ target_parity)
                if left is not None and right is not None:
                    if small_path:
                        formula.add(-left, -right)
                    else:
                        paths.append(formula.conjunction(left, right))
            if not small_path:
                formula.exactly_one(paths)

    return formula, options


def verify_model(path, options, output):
    true_literals = {
        int(word) for line in path.read_text().splitlines() if line.startswith("v ")
        for word in line[2:].split() if int(word) > 0
    }
    edges = set()

    def small(group, x):
        return 3 * group + x

    def large(cycle, x, parity):
        return 15 + 6 * cycle + 3 * parity + x

    def connect(x, y):
        edges.add(tuple(sorted((x, y))))

    for i, j in combinations(range(5), 2):
        for x in range(3):
            connect(small(i, x), small(j, (-x + SMALL_OFFSETS[i, j]) % 3))
    for i, x, parity in product(range(20), range(3), (0, 1)):
        connect(small(i // 4, x), large(i, x, parity))
    for (i, j), (weight, choices) in options.items():
        chosen = [(p, s, c) for var, p, s, c in choices if var in true_literals]
        (relative, slope, offset), = chosen
        for x, y, parity in product(range(3), range(3), (0, 1)):
            if (((slope * x + offset) % 3 == y) == (weight == 1)):
                connect(large(i, x, parity), large(j, y, parity ^ relative))
    neighbors = [set() for _ in range(135)]
    for i, j in edges:
        assert i < j
        neighbors[i].add(j)
        neighbors[j].add(i)
    assert all(len(row) == 12 for row in neighbors)
    assert all(len(neighbors[i] & neighbors[j]) <= 1 for i, j in combinations(range(135), 2))
    output.write_text("".join(f"{i} {j}\n" for i, j in sorted(edges)))
    print(f"Verified certificate at 135 vertices with {len(edges)} edges")


def main():
    tested_cases = json.loads(Path("hexagon-quotients.json").read_text())
    mode, id_text, name = sys.argv[1:4]
    case = tested_cases[int(id_text)]
    formula, options = build(case["matrix"])
    path = Path(name)
    if mode == "generate":
        formula.write(path)
        print(id_text, formula.variables, len(formula.clauses))
    else:
        assert mode == "verify"
        verify_model(path, options, Path(sys.argv[4]))


if __name__ == "__main__":
    main()
