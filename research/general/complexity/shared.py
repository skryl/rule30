"""Share one of four recursive calls for deterministic reachability.

The address calculation returns only constants or ordinary adjacency
bits. Missing successors are allowed in the default version. The faster
total version assumes one successor per nontarget vertex.
"""
from argparse import ArgumentParser
from functools import cache

from research.general.complexity import graph_alarm, matrix, route


@cache
def units(n, depth, total=False):
    """Numbers of ten-command groups for a single target and for existence."""
    if n < 1 or depth < 0:
        raise ValueError("positive width and nonnegative depth required")
    one, any_end = 1, n
    for _ in range(depth):
        first = 1 if total else any_end
        one, any_end = first+3*n*one, first+n*(one+2*any_end)
    return one, any_end


def size(n, depth, total=False):
    return 10*units(n, depth, total)[0] + 1


def pin(n, depth, x, z, j, *, total=False, mode=0):
    """Return 0, 1 or (layer, source, destination) for a matrix product."""
    count = size(n, depth, total)
    if not (0 <= x < n and 0 <= z < n and 0 <= j < count and 0 <= mode < 6):
        raise ValueError("invalid endpoint, address or drive")
    if j == count-1:
        return 0
    pos, digit = divmod(j, 10)
    layer = 0
    for d in reversed(range(depth)):
        one, any_end = units(n, d, total)
        first = 1 if total else any_end
        right = one if z is not None else any_end
        a, b, c, last = route.CODES[mode][2]
        if pos < first:
            if total:
                return int(route.CODES[a][0][digit] != "0")
            z, mode = None, a
            continue
        y, pos = divmod(pos-first, 2*right + one)
        if pos < right:
            x, mode = y, b
            layer += 1 << d
        elif pos < right+one:
            z, mode = y, c
            pos -= right
        else:
            x, mode = y, last
            layer += 1 << d
            pos -= right + one
    token = route.CODES[mode][0][digit]
    return (layer, x, pos if z is None else z) if token == "X" else int(token)


def command(n, depth, x, z, j, *, total=False):
    """Give the target a loop for reachability in at most 2**depth steps."""
    key = pin(n, depth, x, z, j, total=total)
    if isinstance(key, int):
        return key
    _, u, v = key
    return int(v == z) if u == z else (u, v)


def commands(n, depth, x, z, edges, *, total=False):
    edges = set(edges)
    rows = {u for u, _ in edges}
    if any(not 0 <= i < n for edge in edges for i in edge):
        raise ValueError("edge outside graph")
    if len(rows) != len(edges):
        raise ValueError("more than one successor")
    if total and len(rows | {z}) != n:
        raise ValueError("missing nontarget successor")
    for j in range(size(n, depth, total)):
        q = command(n, depth, x, z, j, total=total)
        yield q if isinstance(q, int) else int(q in edges)


def predict(n, depth, x, z, edges, *, total=False, backend="auto"):
    return matrix.run(commands(n, depth, x, z, edges, total=total), backend)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--total", action="store_true")
    cli.add_argument("--three", action="store_true", help="run two squarings")
    cli.add_argument("--alarm", action="store_true", help="use the all-time detector layout")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    n = 3 if args.three else 2
    d = n-1
    print("commands", size(n, d, args.total), "previous", route.size(n, d))
    for success in (True, False):
        edges = {(j, j+1) for j in range(n-2)}
        if success or args.total:
            edges.add((n-2, n-1 if success else 0))
        data = commands(n, d, 0, n-1, edges, total=args.total)
        if args.alarm:
            engine, limit, hit = graph_alarm.watch(data, backend=args.backend)
            print(engine, sorted(edges), "through", limit, "first", hit, flush=True)
            got = hit is not None
        else:
            engine, tick, site, got = matrix.run(data, args.backend)
            print(engine, sorted(edges), "tick", tick, "site", site, "raw", got, flush=True)
        if got != success:
            raise AssertionError("reachability mismatch")


if __name__ == "__main__":
    main()
