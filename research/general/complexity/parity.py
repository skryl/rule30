"""Count paths in a layered graph mod 2 using one ordinary Rule 30 row."""
from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.orbits.orbits import sample

# Ten commands for an edge, double transposition, six child modes.
CODES = (
    ("00000X0X00", "02143", (13, 9, 8, 12, 5, 6)),
    ("000010X0X1", "03412", (14, 6, 11, 12, 3, 9)),
    ("01X00X1000", "04321", (12, 3, 9, 14, 6, 11)),
    ("00000X00X0", "10243", (6, 10, 12, 7, 9, 4)),
    ("01000X10X0", "10324", (12, 8, 9, 13, 6, 5)),
    ("000000X0X0", "10432", (9, 7, 12, 10, 6, 4)),
    ("00010X0X10", "21043", (8, 1, 13, 2, 5, 0)),
    ("0001X00X10", "23014", (14, 5, 11, 13, 3, 8)),
    ("001X00X100", "24031", (11, 4, 14, 10, 3, 7)),
    ("000000X00X", "31402", (11, 0, 14, 2, 3, 1)),
    ("0000000X0X", "32104", (13, 3, 8, 14, 5, 11)),
    ("001000X10X", "34201", (10, 5, 7, 13, 4, 8)),
    ("1X00X10000", "41320", (14, 0, 11, 1, 3, 2)),
    ("00001X0X01", "42130", (14, 4, 11, 7, 3, 10)),
    ("00001X00X1", "43210", (13, 4, 8, 10, 5, 7)),
)


def size(n, depth):
    if n < 1 or depth < 0:
        raise ValueError("expected positive width and nonnegative depth")
    return 10*(6*n)**depth + 1


def command(n, depth, x, z, j):
    """Return 0, 1 or an edge address (layer, from, to). Reads no data."""
    count = size(n, depth)
    if not (0 <= x < n and 0 <= z < n and 0 <= j < count):
        raise ValueError("invalid endpoint or command")
    if j == count-1:
        return 0
    mode = layer = 0
    stride = count-1
    for _ in range(depth):
        stride //= 6*n
        digit, j = divmod(j, stride)
        y, visit = divmod(digit, 6)
        mode = CODES[mode][2][visit]
        right = visit % 2
        layer = 2*layer + right
        if right:
            x = y
        else:
            z = y
    token = CODES[mode][0][j]
    return (layer, x, z) if token == "X" else int(token)


def commands(n, depth, x, z, edges):
    for j in range(size(n, depth)):
        q = command(n, depth, x, z, j)
        yield q if isinstance(q, int) else int(q in edges)


def predict(n, depth, x, z, edges, backend="auto"):
    """Install literal fields and observe a single ordinary cell."""
    data = "".join(map(str, commands(n, depth, x, z, edges)))
    t = 12 + finger.TICKS*len(data)
    site = -23-2806*len(data)
    row = finger.install(data)
    engine, [value] = sample(row, [(t, site, 1)], backend)
    return engine, t, site, int(value)


def ways(n, depth, x, z, edges):
    """Independent forward path count on the graph, without permutations."""
    values = [int(i == x) for i in range(n)]
    for stage in range(1 << depth):
        values = [sum(values[i] for i in range(n) if (stage, i, j) in edges)
                  for j in range(n)]
    return values[z]


def demo(two):
    edges = {(0, 0, 0), (0, 0, 1), (1, 0, 1)}
    if two:
        edges.add((1, 1, 1))
    return edges


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for two in (False, True):
        graph = demo(two)
        engine, tick, site, bit = predict(2, 1, 0, 1, graph, args.backend)
        count = ways(2, 1, 0, 1, graph)
        if bit != count % 2:
            raise AssertionError("path parity mismatch")
        print(engine, "paths", count, "tick", tick, "site", site, "raw", bit)
