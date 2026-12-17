"""Balanced two-counter formulas restricted to local Manhattan intersections."""

from functools import lru_cache

from research.double.live_paths.double_live_paths import MOVES, flag
from research.two_reach.overview.two_reach import ONE, ZERO, adjacent, some_true, trim


def midpoints(labels, a, i, j, z):
    """Syntax uses only displacements and labels, never a live table."""
    _, x, y = a
    for q in range(labels):
        for u in range(x-i, x+i+1):
            side = i-abs(u-x)
            for v in range(y-side, y+side+1):
                if z is None or abs(u-z[1])+abs(v-z[2]) <= j:
                    yield q, u, v


def halt_next(labels, a):
    def next_label(q):
        return some_true(("both", ("atom", ("entry", a[0], d, q)), ("atom", flag(a, d)))
                         for d in MOVES)
    return some_true(("both", next_label(q), ("atom", ("terminal", q)))
                     for q in range(labels))


def formula(labels, pc, h):
    """Lean Two.Reach.Local.formula. A missing target asks for HALT directly."""
    if not 0 <= pc < labels or h < 0:
        raise ValueError("invalid start or horizon")

    @lru_cache(maxsize=None)
    def go(n, a, z):
        if n == 0:
            if z is None:
                return "atom", ("terminal", a[0])
            return ONE if a == z else ZERO
        if n == 1:
            return halt_next(labels, a) if z is None else adjacent(a, z)
        i, j = n//2, n-n//2
        return some_true(("both", go(i, a, b), go(j, b, z))
                         for b in midpoints(labels, a, i, j, z))

    result = go(h, (pc, 0, 0), None)
    go.cache_clear()
    return trim(result)


def bounds(labels, h):
    if labels <= 0 or h < 0:
        raise ValueError("invalid label count or horizon")
    k = max(0, h-1).bit_length()
    e = labels.bit_length()-1
    return e+10+k*(e+k+7), e+6+k*(e+k+5)
