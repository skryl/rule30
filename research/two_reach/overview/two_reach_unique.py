"""Disjoint reachability sums on a five-state Rule 30 packet.

The script depends on the label count, start and horizon. Valuation only
answers one program flag or single-register threshold at a time.
"""
from functools import lru_cache

from research.two.barrington import two_barrington as b
from research.double.live_paths.double_live_paths import MOVES, flag, read, shift
from research.two_reach.overview.two_reach_local import midpoints


def _edge(a, d, q):
    entry = "atom", ("entry", a[0], d, q)
    f = flag(a, d)
    return entry if f[0] == "one" else ("both", entry, ("atom", f))


def _exact(a, z):
    return ("choice", tuple(_edge(a, d, z[0]) for d in MOVES if shift(a, (d, z[0])) == z))


def _accepting(labels, a):
    def at(q):
        return "choice", tuple(_edge(a, d, q) for d in MOVES)
    return ("choice", tuple(("both", at(q), ("atom", ("terminal", q))) for q in range(labels)))


def plan(labels, pc, h):
    """A DAG of products and conjunctions. Each product has disjoint terms."""
    if not 0 <= pc < labels or h < 0:
        raise ValueError("invalid start or horizon")

    @lru_cache(maxsize=None)
    def build(n, a, z):
        if n == 0:
            return ("atom", ("terminal", a[0])) if z is None else ("const", a == z)
        if n == 1:
            return _accepting(labels, a) if z is None else _exact(a, z)
        i, j = n//2, n-n//2
        return ("choice", tuple(("both", build(i, a, c), build(j, c, z))
                                for c in midpoints(labels, a, i, j, z)))

    result = build(h, (pc, 0, 0), None)
    build.cache_clear()
    return result


def _parts(f, cycle):
    if f[0] == "choice":
        return ((g, cycle) for g in f[1]), ""
    if f[0] == "const":
        return (), b.FIXED[cycle] if f[1] else ""
    calls, data = b.parts(f, cycle, False)
    return ((g, q) for g, q, _ in calls), data


def script(f, cycle=0):
    calls, data = _parts(f, cycle)
    for g, q in calls:
        yield from script(g, q)
    for c in data:
        yield ("ask", f[1]) if c == "X" else int(c)


def count(f):
    """Include the request bit. Do not expand the entire command list."""
    cache = {}

    def size(g, q):
        key = id(g), q
        if key not in cache:
            calls, data = _parts(g, q)
            cache[key] = len(data)+sum(size(a, p) for a, p in calls)
        return cache[key]

    return 1+size(f, 0)


def commands(program, state, h, wanted=True):
    if wanted not in (0, 1):
        raise ValueError("expected Boolean request")
    pc, x, y = state
    f = plan(len(program), pc, h)
    yield int(wanted)
    for pin in script(f):
        yield int(read(program, x, y, pin[1])) if isinstance(pin, tuple) else pin


def bound(labels, h):
    if labels < 1 or h < 0:
        raise ValueError("invalid label count or horizon")
    k = max(0, h-1).bit_length()
    return 1+400*labels*(36*labels)**k*2**(k*(k-1))


def deadline(f):
    return 13*((3*count(f)+106)*2049)+4
