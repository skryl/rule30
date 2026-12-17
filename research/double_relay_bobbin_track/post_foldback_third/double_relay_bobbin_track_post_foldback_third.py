"""Generate and check the signed three-step western-period certificate."""
from itertools import product

from research.double_relay_bobbin_track.post_foldback.double_relay_bobbin_track_post_foldback import Tail, previous


# Binary pairs 00, 01, 10, 11 are numbered 0, 1, 2, 3.
# The unordered comparisons 01, 02/03 and 12/13 remain distinct
# after one reverse step. Choose one representative of each class.
REP = ((0, 1), (0, 2), (1, 2))


def prev(b, u):
    return 2*(b ^ (u > 0))+(u >> 1)


def shape(u, v):
    a, b = sorted((u, v))
    if a == b or a >= 2:
        return 3
    return 0 if b < 2 else 1 if a == 0 else 2


def change(b, q):
    u, v = REP[q]
    return shape(prev(b, u), prev(b, v))


def advance(state, b):
    """Canonicalize the new state and record any exchange in half-turns."""
    p, u, v, q, r = state
    i, j = REP[p]
    z, w = prev(b, i), prev(b, j)
    p = shape(z, w)
    u, v = prev(z >> 1, u), prev(w >> 1, v)
    q, r = change(u >> 1, q), change(v >> 1, r)
    if 3 in (p, q, r):
        return None
    if z < w:
        return (p, u, v, q, r), 0
    return (p, v, u, r, q), 4


def graph():
    nodes = product(range(3), range(4), range(4), range(3), range(3))
    return {s: [edge for b in (0, 1) if (edge := advance(s, b)) is not None]
            for s in nodes}


def components(g):
    """Strongly connected components in topological order."""
    seen, order = set(), []

    def visit(v):
        if v not in seen:
            seen.add(v)
            for w, _ in g[v]:
                visit(w)
            order.append(v)

    for v in g:
        visit(v)
    inv = {v: [] for v in g}
    for v in g:
        for w, _ in g[v]:
            inv[w].append(v)
    owner, groups = {}, []

    def mark(v):
        if v not in owner:
            owner[v] = len(groups)-1
            groups[-1].add(v)
            for w in inv[v]:
                mark(w)

    for v in reversed(order):
        if v not in owner:
            groups.append(set())
            mark(v)
    return owner, groups


def labels():
    """High bits give height. Low three bits give signed orientation."""
    g = graph()
    owner, groups = components(g)
    out = {}
    for i in reversed(range(len(groups))):
        group = groups[i]
        level = max([0] + [out[w]//16+1 for v in group for w, _ in g[v] if owner[w] != i])
        rate = int(len(group) == 4)

        def fill(v, direction):
            value = 8*(2*level+rate)+direction
            if v in out:
                if out[v] != value:
                    raise AssertionError(("orientation", v, value, out[v]))
                return
            out[v] = value
            for w, exchange in g[v]:
                if owner[w] == i:
                    fill(w, (direction+rate+exchange) % 8)

        fill(min(group), 0)
    return bytes(out[v] for v in g)


def verify(data):
    """Check all transitions, including both input orientations."""
    g = graph()
    if len(data) != len(g):
        raise ValueError("one label is required per valid state")
    table = dict(zip(g, data))
    for s in g:
        h, phase = divmod(table[s], 8)
        for t, swap in g[s]:
            k, end = divmod(table[t], 8)
            for offset in (0, 4):
                if k > h or (k == h and (end+swap+offset) % 8 != (phase+offset+h % 2) % 8):
                    raise AssertionError(("edge", s, t, swap, offset))
    return sum(map(len, g.values()))


def limit(output, ticks):
    """Pick the smallest aligned multiple needed for this loop."""
    if ticks < 0:
        raise ValueError("negative duration")
    p = len(output.loop)
    while p % 8:
        p *= 2
    if len(set(output.loop)) == 1 and p % 3:
        p *= 3
    q = p << ((ticks+2)//3)
    return len(output.prefix)+16*(q-p), q


def history(output, pairs):
    rows = [output]
    for t, pair in enumerate(pairs, 1):
        row = previous(rows[-1], pair)
        a, q = limit(output, t)
        if q % len(row.loop) or len(row.prefix) > a:
            raise AssertionError((t, row, a, q))
        rows.append(row)
    return tuple(rows)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loop", nargs="?", default="00110011")
    parser.add_argument("pairs", nargs="?", default="000")
    parser.add_argument("--labels", action="store_true")
    args = parser.parse_args()
    data = labels()
    print(len(data), "states,", verify(data), "edges")
    if args.labels:
        print(int.from_bytes(data, byteorder="little"))
    output = Tail("", args.loop)
    for t, row in enumerate(history(output, map(int, args.pairs))):
        print(t, "period", len(row.loop), "divides", limit(output, t)[1])
