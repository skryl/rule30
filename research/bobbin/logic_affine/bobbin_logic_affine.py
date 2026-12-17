"""Batch symmetries and direct unary lengths on Bobbin's five-rule FIFO."""
from itertools import product

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    PUT, State, send,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def mass(word):
    """Number of child highs modulo five."""
    return sum(len(PUT[d]) for d in word) % 5


def exponent(horizon):
    """Power of five whose copies fix all phase paths of this depth."""
    if horizon < 0:
        raise ValueError("negative horizon")
    return horizon - horizon // 3


def word(layout, n):
    """Even slots supply fixed words and odd slots supply variable runs."""
    if n < 0:
        raise ValueError("negative count")
    return sum((block*n if j % 2 else block for j, block in enumerate(layout)), ())


def result(layout, cursor, horizon, t):
    """Measure n = 5**exponent(horizon) * t with no supplied phase path."""
    n = 5**exponent(horizon) * t
    state = State(cursor, word(layout, n))
    path = []
    for _ in range(horizon):
        path.append(state.write)
        state = send(*state)
    return tuple(path), state.write, len(state.ones)


def triples(width=2):
    """Check all entering paths on exactly width highs."""
    cases = 0
    for block in product(range(5), repeat=width):
        for path in product(range(5), repeat=3):
            if drive(path, block*25)[0] != path:
                raise AssertionError((block, path))
            cases += 1
    return cases


if __name__ == "__main__":
    print(f"{triples()} two-high blocks and three-phase paths checked")
    demo = ((1, 4), (4, 3), (3,), (2, 1, 4), (0,))
    for t in range(5):
        path, cursor, size = result(demo, 4, 3, t)
        print(f"n={25*t} path={path} final={cursor} highs={size}")
