"""Follow a partial function on a single orbit. Missing edges are allowed."""
from argparse import ArgumentParser

from research.general.complexity import matrix

# Ten commands per edge, a five-cycle, then four visits for each midpoint.
CODES = (
    ("000XXX0X00", "24103", (4, 3, 2, 1)),
    ("0X000X00XX", "13042", (0, 2, 5, 4)),
    ("00X000X0XX", "14302", (5, 1, 0, 3)),
    ("0000XXX0X0", "20413", (2, 0, 4, 5)),
    ("X000X0X0X0", "30421", (1, 5, 3, 0)),
    ("0X000X0X0X", "32041", (3, 4, 1, 2)),
)


def size(n, depth):
    return matrix.size(n, depth, 4)


def command(n, depth, x, z, j):
    """A constant or an ordered pair. Only the target gets a forced loop."""
    key = matrix.command(n, depth, x, z, j, CODES)
    if isinstance(key, int):
        return key
    _, a, b = key
    return int(z == b) if a == z else (a, b)


def commands(n, depth, x, z, edges):
    for j in range(size(n, depth)):
        q = command(n, depth, x, z, j)
        yield q if isinstance(q, int) else int(q in edges)


def predict(n, depth, x, z, edges, backend="auto"):
    edges = set(edges)
    if len(edges) != len({u for u, _ in edges}):
        raise ValueError("the theorem requires at most one successor per vertex")
    if any(not 0 <= i < n for edge in edges for i in edge):
        raise ValueError("edge outside graph")
    return matrix.run(commands(n, depth, x, z, edges), backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--three", action="store_true",
                        help="two squarings on three vertices, 9,769,992 ticks")
    args = parser.parse_args()
    n = 3 if args.three else 2
    for success in (True, False):
        edges = {(j, j+1) for j in range(n-2)}
        edges.add((n-2, n-1 if success else 0))
        engine, tick, site, bit = predict(n, n-1, 0, n-1, edges, args.backend)
        print(engine, sorted(edges), "tick", tick, "site", site, "raw", bit, flush=True)
        if bit != success:
            raise AssertionError("reachability mismatch")
