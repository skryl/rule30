"""A single Y decision can alter X at every later return.

Each launch reads X=H+2a, Y=K+b. H,K are unread unary lengths.
The packet at offsets 42,78 carries b and the complement of a.
No external choice controls an ordinary evolution.
"""
from __future__ import annotations

import argparse
from typing import NamedTuple

from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.parity.two_feedback_parity import DETECTOR
from research.two_feedback.quad.two_feedback_quad import LEVELS
from research.two_feedback.quad.two_feedback_quad_board import seed


class State(NamedTuple):
    pc: str
    x: int
    y: int


# Nonzero exit first, as in Two.step.
PROGRAM = {
    "openX": ("decX", "testY", "check"),
    "charged": ("decX", "second", "sink"),
    "second": ("decX", "last", "sink"),
    "last": ("decX", "chargedY", "sink"),
    "testY": ("decY", "openX", "raiseBoth"),
    "chargedY": ("decY", "pay", "raiseY"),
    "raiseBoth": ("incY", "pay"),
    "raiseY": ("incY", "openX"),
    "pay": ("incX", "pay2"),
    "pay2": ("incX", "charged"),
    "check": ("decY", "sink", "stop"),
    "sink": ("decY", "sink", "sink"),
    "stop": ("halt",),
}


def step(state: State) -> State:
    pc, x, y = state
    op, *exits = PROGRAM[pc]
    if op == "halt":
        return state
    if op == "incX":
        return State(exits[0], x+1, y)
    if op == "incY":
        return State(exits[0], x, y+1)
    if op == "decX":
        return State(exits[x == 0], max(0, x-1), y)
    return State(exits[y == 0], x, max(0, y-1))


def advance(state: State) -> tuple[State, ...]:
    """All source states up to the next launch or terminal branch."""
    seen = []
    while True:
        state = step(state)
        seen.append(state)
        if state.pc in ("openX", "charged", "sink", "stop"):
            return tuple(seen)


class Launch(NamedTuple):
    tick: int
    site: int
    state: State
    x_zero: int
    trimmed_zero: int
    y_zero: int
    grant: int | None


class Trace(NamedTuple):
    launches: tuple[Launch, ...]
    hits: tuple[int, ...]


def replay(row, edit: int | None = None) -> Trace:
    """Read only the installed patch. Scan both high tracks to their end.

    The optional edit flips a single physical cell at t=546*edit+201.
    The first two high-track lengths are reconstructed from the observed
    command headers, independently of the source instruction interpreter.
    """
    turns, rem = divmod(len(row.data)-102, 72)
    if rem or turns < 42 or row.start != -66*turns or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    horizon = 13*turns+27
    lo, hi = -64-horizon, 101+horizon
    cells = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    hits, flags, grants = [], [], []
    high_x = high_y = 0
    scan = True
    live = True
    active = False
    for tick in range(horizon+1):
        n, offset = divmod(tick, 546)
        center = 6*turns-252*n
        j = center-lo-tick
        if offset == 0 and scan:
            # Even after X is empty, read any unused positive Y commands.
            active = bool(cells >> (j-11) & 1)
            k_positive = not (cells >> (j-1) & 1)
            high_x += active
            high_y += k_positive
            scan = active or k_positive
            if live:
                a = 1 - (cells >> (j+78) & 1)
                b = cells >> (j+42) & 1
                if (cells >> j) & MASK != LEVELS[2*a+b]:
                    raise AssertionError("unrecognized launch packet")
        if live and offset == 90:
            x_zero = cells >> (j+53) & 1
        if live and offset == 92:
            trimmed_zero = cells >> (j-6) & 1
        if live and offset == 96:
            y_zero = cells >> (j+53) & 1
            flags.append((a, b, x_zero, trimmed_zero, y_zero))
            live = active
        if live and offset == 201:
            grants.append(cells >> (j-20) & 1)
            if n == edit:
                cells ^= 1 << (j-20)
        if (cells >> (-64-lo-tick)) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        cells ^= (cells >> 1) | (cells >> 2)
    if edit is not None and not 0 <= edit < len(grants):
        raise ValueError("edit must select a positive high-X launch")
    if scan or live or len(flags) != high_x+1:
        raise AssertionError("unterminated high tracks")
    launches = []
    for n, (a, b, x_zero, trimmed_zero, y_zero) in enumerate(flags):
        state = State("charged" if a else "openX", high_x-n+2*a, max(high_y-n, 0)+b)
        launches.append(Launch(546*n, 6*turns-252*n+53, state, x_zero, trimmed_zero, y_zero,
                               grants[n] if n < len(grants) else None))
    return Trace(tuple(launches), tuple(hits))


def verify(trace: Trace, edit: int | None = None) -> None:
    """Independently check the recovered machine states and alarm."""
    for n, visit in enumerate(trace.launches):
        pc, x, y = visit.state
        assert visit.x_zero == (x == 0) and visit.y_zero == (y == 0)
        assert visit.trimmed_zero == (x == 2*(pc == "charged"))
        target = advance(visit.state)[-1]
        if visit.grant is None:
            assert n+1 == len(trace.launches) and target.pc in ("sink", "stop")
            turns = (trace.launches[0].site-53)//6
            assert trace.hits == ((13*turns+4,) if target.pc == "stop" else ())
            return
        assert visit.grant == (pc == "openX" and y == 0)
        if n == edit:
            if target.pc == "charged":
                target = State("openX", target.x-2, target.y)
            else:
                target = State("charged", target.x+2, target.y)
        assert target == trace.launches[n+1].state
    raise AssertionError("missing terminal launch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", type=int, help="index of credit enable to invert")
    args = parser.parse_args()
    observed = replay(seed(args.x, args.y), args.edit)
    verify(observed, args.edit)
    for visit in observed.launches:
        print(visit)
    print("Detector hits", observed.hits)
