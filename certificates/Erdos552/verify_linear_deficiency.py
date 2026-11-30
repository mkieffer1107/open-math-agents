"""Replay the finite-field spectrum at Q=8 using integer adjacency moments."""


def multiply(x, y):
    """Multiply in F_2[X]/(X^3 + X + 1)."""
    value = 0
    while y:
        if y & 1:
            value ^= x
        x <<= 1
        if x & 8:
            x ^= 11
        y >>= 1
    return value


def main():
    size = 8
    columns = range(2, size)
    degree = len(columns)
    vertices = [(x, y) for x in columns for y in range(size)]
    order = len(vertices)
    index = {vertex: i for i, vertex in enumerate(vertices)}
    rows = [{index[z, y ^ multiply(x, z)] for z in columns}
            for x, y in vertices]
    for i, row in enumerate(rows):
        assert len(row) == degree and i not in row
        assert all(i in rows[j] for j in row)
        assert all(len(row & other) <= 1 for other in rows[:i])

    # The first n power sums determine the degree-n characteristic polynomial.
    power = [[int(i == j) for j in range(order)] for i in range(order)]
    for exponent in range(1, order + 1):
        power = [[sum(power[u][j] for u in row) for j in range(order)]
                 for row in rows]
        actual = sum(power[i][i] for i in range(order))
        expected = degree**exponent + (degree//2)*(-2)**exponent
        if exponent % 2 == 0:
            expected += size * 2**(exponent//2)
            expected += (size-1)*(size-4) * size**(exponent//2)
        assert actual == expected
    print(f"order={order} degree={degree} moments={order} nullity=8 signature_nonprincipal=-3")


if __name__ == "__main__":
    main()
