"""Balanced bounded two-counter reachability from independent literal queries."""

from functools import lru_cache
from itertools import product

from research.double.live_paths.double_live_paths import MOVES, flag, read, shift


ZERO = ("zero",)
ONE = ("neg", ZERO)


def some_true(fs):
    """De Morgan OR, padded exactly like Two.Reach.someTrue in Lean."""
    level = [("neg", f) for f in fs]
    level.extend([ONE]*((1 << max(1, len(level).bit_length()))-len(level)))
    while len(level) > 1:
        level = [("both", a, b) for a, b in zip(level[::2], level[1::2])]
    return "neg", level[0]


def adjacent(a, b):
    def arc(d):
        if shift(a, (d, b[0])) != b:
            return ZERO
        return ("both", ("atom", ("entry", a[0], d, b[0])), ("atom", flag(a, d)))
    return some_true(arc(d) for d in MOVES)


def formula(labels, pc, h):
    """Tuple syntax only. Construction does not know the program, X or Y."""
    if not 0 <= pc < labels or h < 0:
        raise ValueError("invalid start or horizon")
    vertices = tuple(product(range(labels), range(-h, h+1), range(-h, h+1)))

    @lru_cache(maxsize=None)
    def segment(n, a, b):
        if n == 0:
            return ONE if a == b else ZERO
        if n == 1:
            return adjacent(a, b)
        return some_true(("both", segment(n//2, a, c), segment(n-n//2, c, b))
                         for c in vertices)

    result = some_true(("both", segment(h, (pc, 0, 0), b), ("atom", ("terminal", b[0])))
                       for b in vertices)
    segment.cache_clear()
    return result


def _fold(f, zero, atom, neg, both):
    # Repeated segments may be shared. Avoid hashing the expanded formula tree.
    cache = {}

    def visit(g):
        key = id(g)
        if key not in cache:
            op = g[0]
            if op == "zero":
                value = zero
            elif op == "atom":
                value = atom(g[1])
            elif op == "neg":
                value = neg(visit(g[1]))
            elif op == "both":
                value = both(visit(g[1]), visit(g[2]))
            else:
                raise ValueError("unknown formula node")
            cache[key] = value
        return cache[key]

    return visit(f)


def trim(f):
    """Eliminate constant branches and double negations, independent of valuation."""
    def both(a, b):
        if a == ZERO or b == ZERO:
            return ZERO
        if a == ONE:
            return b
        if b == ONE:
            return a
        return "both", a, b

    return _fold(f, ZERO, lambda x: ("atom", x),
                 lambda x: x[1] if x[0] == "neg" else ("neg", x), both)


def evaluate(program, x, y, f):
    return _fold(f, False, lambda a: read(program, x, y, a),
                 lambda a: not a, lambda a, b: a and b)


def depth(f):
    return _fold(f, 0, lambda _: 0, lambda a: a+1, lambda a, b: 1+max(a, b))


def rank(f):
    return _fold(f, 0, lambda _: 0, lambda a: a, lambda a, b: 1+max(a, b))


def bounds(labels, h):
    """Lean depth and binary-rank bounds."""
    log_v = (labels*(2*h+1)**2).bit_length()-1
    log_h = max(0, h.bit_length()-1)
    return 6+(log_h+2)*(log_v+4), 4+(log_h+2)*(log_v+2)
