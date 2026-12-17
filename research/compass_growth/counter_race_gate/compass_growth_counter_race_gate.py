"""Replace a single raw Grid debit and check an independent accepting suffix.

At the requested actual pass and paid count, keep the initialized reader,
flip only its current tap, then run Rule 30. The subsequent controller
state is compared on every tick to the controller on a separate input.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_grid.compass_growth_counter_race_grid import (
    BACK, BEGIN, D0, D1, ENTER, GROW, STOP, TABLE, TAPS, Watch, grid, tick,
)
from research.compass_growth.counter_race_march.compass_growth_counter_race_march import encode
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


class Frame(NamedTuple):
    t: int
    zero: int
    row: int
    w: Watch


class Result(NamedTuple):
    original: int
    reference: int
    site: int
    old_y: int
    kept_x: int
    turns: tuple
    stop: int
    first: int
    matched: int
    rejected: int


def setup(k, d):
    if min(k, d) < 0:
        raise ValueError("expected natural pass counts")
    b, c = grid(k+d+1, k, k+1), grid(d, d, d)
    return b, c, c.x+c.y//3


def bit(f):
    if f.w.wait or f.w.pc not in TAPS:
        return None
    return f.row >> (f.zero+f.w.j+TAPS[f.w.pc]) & 1


def lit(f):
    return f.row >> (f.zero-2) & 15 == 12


def advance(f):
    return Frame(f.t+1, f.zero-1, step(f.row), tick(f.w, bit(f)))


def approach(board, index, paid):
    """Count BEGIN encounters and debit visits on the physical path."""
    depth = 858*board.u+28
    f = Frame(0, depth, encode(board.h, board.u, depth), Watch(ENTER, 858*board.x))
    phase, count = -1, 0
    state = State(ENTER, board.x, board.y)
    while f.zero >= 2:
        if lit(f) or f.w.pc in (GROW, STOP):
            raise AssertionError(("premature verdict", f.t, f.w))
        if not f.w.wait:
            if state.pc != f.w.pc:
                raise AssertionError(("observer", f.t, state, f.w))
            if state.pc == BEGIN:
                phase, count = phase+1, 0
            if D0 <= state.pc < D0+3:
                count += 1
                if (phase, count) == (index, paid):
                    return f, state
            state = state.step(TABLE)
        f = advance(f)
    raise AssertionError("requested contact absent")


def unchanged(f, state):
    """Continue the original donor row through its finite replay horizon."""
    rejected = None
    while f.zero >= 2:
        if lit(f):
            raise AssertionError(("unexpected unedited alarm", f.t))
        if not f.w.wait:
            if state.pc != f.w.pc:
                raise AssertionError(("observer", f.t, state, f.w))
            if state.pc == GROW and rejected is None:
                rejected = f.t
            state = state.step(TABLE)
        f = advance(f)
    if rejected is None:
        raise AssertionError("missing unedited growth")
    return rejected


def switch(f):
    if f.w.pc != D0 or bit(f) != 0:
        raise AssertionError(("expected an ordinary positive D0", f.t, f.w))
    site = f.w.j+29
    changed = f._replace(row=f.row ^ (1 << (f.zero+site)))
    a, b = advance(f), advance(changed)
    if (a.w.pc, b.w.pc) != (D1, BACK):
        raise AssertionError("the two arms did not diverge")
    if (a.row >> (a.zero+site+1) & 1, b.row >> (b.zero+site+1) & 1) != (1, 0):
        raise AssertionError("the following write did not change")
    return changed


def replay(k=0, d=0):
    b, c, r = setup(k, d)
    f, start = approach(b, k, r)
    g, state = approach(c, 0, r)
    if f.w != g.w or start.y <= 0 or start._replace(y=0) != state or bit(g) != 1:
        raise AssertionError(("incompatible checkpoints", f.w, g.w, start, state))
    old, ref, site = f.t, g.t, f.w.j+29
    rejected = unchanged(f, start)
    f = switch(f)
    turns, stop = [], None
    while min(f.zero, g.zero) >= 2:
        if f.w != g.w or bit(f) != bit(g) or lit(f) != lit(g):
            raise AssertionError(("continuation", f.t, g.t, f.w, g.w))
        if not f.w.wait:
            if f.w.pc != state.pc:
                raise AssertionError(("instruction", f.t, state, f.w))
            if state.pc == D0 and bit(f):
                turns.append((f.t, state.x))
            if state.pc == STOP and stop is None:
                stop = f.t
            state = state.step(TABLE)
        if lit(f):
            if stop is None or f.t <= stop or len(turns) != d+1:
                raise AssertionError(("unexpected first alarm", f.t, stop, turns))
            if f.t != old-(286*r+7)+858*r+26 or g.t != 858*c.u+26:
                raise AssertionError(("wrong alarm dates", f.t, g.t))
            return Result(old, ref, site, start.y, start.x, tuple(turns), stop, f.t,
                          f.t-old+1, rejected)
        f, g = advance(f), advance(g)
    raise AssertionError("the paired alarm failed to arrive")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=0)
    parser.add_argument("d", type=int, nargs="?", default=0)
    args = parser.parse_args()
    print(replay(args.k, args.d))
