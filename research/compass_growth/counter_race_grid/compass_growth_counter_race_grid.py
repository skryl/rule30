"""A two-counter ternary program on an independent square of inputs.

The moving reader sees ordinary Rule 30 samples and a coincidence test
at -1. The separate stationary detector reads 0011 on every tick. Its
launches have already been set up as an arithmetic comparison.
"""

import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race_march.compass_growth_counter_race_march import encode
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


ENTER, BEGIN, D0, D1, D2, CREDIT, BACK, REFILL, STOP, GROW = range(10)
TABLE = (
    ("decY", D1, STOP), ("decY", D1, STOP),
    ("decY", D1, BACK), ("decY", D2, STOP), ("decY", CREDIT, GROW),
    ("incX", D0), ("decX", REFILL, BEGIN), ("incY", BACK), ("halt",), ("incX", GROW),
)
TAPS = {ENTER: 14, BEGIN: 2, D0: 29, D1: 29, D2: 29, CREDIT: 29}


class Board(NamedTuple):
    n: int
    i: int
    j: int
    x: int
    y: int
    h: int
    u: int


class Watch(NamedTuple):
    pc: int
    j: int
    wait: int = 0
    rest: int = 0


class Event(NamedTuple):
    tick: int
    w: Watch
    bit: int | None
    next_pc: int


class Result(NamedTuple):
    events: tuple
    first: int | None
    through: int
    growth: int


def grid(n, i, j):
    if not 0 <= i <= n or not 0 <= j <= n:
        raise ValueError("expected 0 <= i,j <= n")
    c = 3**max(2*n, n+2)
    x, y = 2*3**i, 3*c+3*3**j
    return Board(n, i, j, x, y, 3*c+7*3**i, y+2*x)


def parse(word):
    if set(word)-set("01"):
        raise ValueError("expected a binary word")
    n = (len(word)+1)//2
    return grid(n, word[:n].count("1"), word[n:].count("1"))


def route(pc, home, bit):
    """Successor, duration, signed displacement. No counters or dates."""
    if pc == ENTER:
        return (STOP, 1, 0) if bit else (D1, 293, 268)
    if pc == BEGIN:
        return (D1, 268, 268) if bit else (STOP, 1, 0)
    if D0 <= pc <= D2:
        if bit:
            if pc == D0:
                return BACK, 17, 17
            return (STOP if pc == D1 else GROW), 1, 0
        return (CREDIT, 1, 1) if pc == D2 else (pc+1, 286, 286)
    if pc == CREDIT:
        return (D0, 285, 285) if bit else (CREDIT, 1, 0)
    if pc == BACK:
        return (BEGIN, 1, 1) if home else (REFILL, 1, -1)
    if pc == REFILL:
        return BACK, 857, -857
    if pc in (STOP, GROW):
        return pc, 1, 0
    raise ValueError("unknown pc")


def tick(w, bit):
    pc, j, wait, rest = w
    if not wait:
        pc, wait, rest = route(pc, j == -1, bit)
    speed = (rest > 0)-(rest < 0)
    return Watch(pc, j+speed, wait-1, rest-speed)


def observe(row, depth, through, start):
    """No access to the grid indices or source amounts after initialization."""
    if depth < through+2:
        raise ValueError("not enough low rays for the detector")
    w, first, probe = Watch(ENTER, start), None, None
    events, growth = [], 0
    for t in range(through+1):
        zero = depth-t
        if first is None and row >> (zero-2) & 15 == 12:
            first = t
        if probe is not None:
            if row >> (zero+probe) & 1 != 1:
                raise AssertionError(("missing credit write", t, probe))
            probe = None
        bit = None
        if w.wait == 0 and w.pc in TAPS:
            site = w.j+TAPS[w.pc]
            bit = row >> (zero+site) & 1
            if D0 <= w.pc <= D2 and not bit:
                probe = site+1
        nxt = tick(w, bit)
        if w.pc == GROW:
            if nxt != w:
                raise AssertionError("unstable increment loop")
            growth += 1
        elif w.wait == 0 and w.pc != STOP:
            events.append(Event(t, w, bit, nxt.pc))
        w, row = nxt, step(row)
    return Result(tuple(events), first, through, growth)


def verify(b, out):
    """Independent ordinary two-counter interpreter, run after observation."""
    state = State(ENTER, b.x, b.y)
    for e in out.events:
        after = state.step(TABLE)
        if (state.pc, after.pc) != (e.w.pc, e.next_pc):
            raise AssertionError(("instruction", state, e, after))
        state = after
    for _ in range(out.growth):
        if state.pc != GROW:
            raise AssertionError(("unexpected increments", state))
        state = state.step(TABLE)
    if state.pc != (STOP if b.j <= b.i else GROW):
        raise AssertionError(("verdict", b, state))
    expected = 858*b.u+26 if b.j <= b.i else None
    if out.first != expected:
        raise AssertionError(("alarm", b, out.first, expected))


@lru_cache(maxsize=6)
def replay(b):
    through = 858*b.u+26
    depth = through+2
    out = observe(encode(b.h, b.u, depth), depth, through, 858*b.x)
    verify(b, out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="binary word, split into halves")
    args = parser.parse_args()
    board = parse(args.word)
    print(board)
    trial = replay(board)
    print("through", trial.through, "first 0011", trial.first)
    x = State(ENTER, board.x, board.y)
    for event in trial.events:
        if event.w.pc in (BEGIN, ENTER) or (D0 <= event.w.pc <= D2 and event.bit):
            print(event.tick, x, "site", event.w.j, "bit", event.bit, "next", event.next_pc)
        x = x.step(TABLE)
    print("decision", trial.events[-1].tick+1, "growth steps observed", trial.growth)
