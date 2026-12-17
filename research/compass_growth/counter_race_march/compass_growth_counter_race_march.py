"""Unrestricted split comparison and doubling with a reader and a blind walker.

Replay every ordinary Rule 30 tick through the selected eastern return.
--flip intentionally changes just site 8 there and resumes ordinary dynamics.
The observer has no input values, signed coordinates as sensors, or dates.
"""

import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race_bridge.compass_growth_counter_race_bridge import periodic
from research.forward_loom.escort.forward_loom_escort import inverse
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


(CHECK_Y, CHECK_X, FIRST_PUT, COLLECT, PUT, FIRST_WEST, FIRST_WY, FIRST_WY2,
 WEST, WY, WY2, EAST, HALF, EX, EX2, STOP) = range(16)
TABLE = (
    ("decY", CHECK_X, STOP), ("decX", CHECK_Y, FIRST_PUT),
    ("incX", COLLECT), ("decY", PUT, FIRST_WEST), ("incX", COLLECT),
    ("decX", FIRST_WY, EAST), ("incY", FIRST_WY2), ("incY", FIRST_WEST),
    ("decX", WY, EAST), ("incY", WY2), ("incY", WEST),
    ("decY", HALF, WEST), ("decY", EX, STOP), ("incX", EX2), ("incX", EAST),
    ("halt",),
)
OFFSET = {CHECK_Y: 2, CHECK_X: 4, FIRST_PUT: 2, COLLECT: 23, PUT: 23, EAST: 8, HALF: 8}
IDLE, START, REST = "idle", "start", "rest"


class Watch(NamedTuple):
    pc: int = CHECK_Y
    act: int = 0
    wait: int = 25
    reader: int = 0
    scout: int = 0
    phase: int | str = IDLE  # 0..2 walking, -22..-1 resting


class Event(NamedTuple):
    tick: int
    w: Watch
    bit: int | None
    next_pc: int


class Result(NamedTuple):
    events: tuple
    first: int | None
    through: int
    change: int | None


@lru_cache(maxsize=24)
def lower(x, depth):
    """Pull the single X discrepancy back through an independently periodic field."""
    duration = 858*x+55
    front = 11-duration
    width = depth+front+1
    if width <= 0:
        return periodic(12-depth, depth)
    # Latest pair first. At t=duration the ether is back in phase.
    trace = (periodic(12+front+1+40*t, 2) for t in reversed(range(duration)))
    target = periodic(12-depth+duration, width) | (1 << (width-1))
    return inverse(target, width, trace) | (periodic(12+front+1, -front-1) << width)


def encode(x, y, depth):
    """Restrict the fixed infinite initial row to rays r >= -depth."""
    if min(x, y, depth) < 0:
        raise ValueError("expected nonnegative X, Y and depth")
    head = 13+429*y
    upper = periodic(12, head) | (7 << head)
    return lower(x, depth) | (upper << depth)


def route(pc, bit, here):
    """Output PC, local walker command, reader motion, and duration."""
    if pc == CHECK_Y:
        return (CHECK_X, None, 0, 27) if bit else (STOP, None, 0, 1)
    if pc == CHECK_X:
        return (CHECK_Y, None, 0, 831) if bit else (FIRST_PUT, START, 1, 1)
    if pc == FIRST_PUT:
        return (FIRST_PUT, None, 0, 1) if bit else (COLLECT, None, 1, 262)
    if pc == COLLECT:
        return (FIRST_WEST, None, 1, 23) if bit else (PUT, None, 1, 1)
    if pc == PUT:
        return (COLLECT, None, 1, 285) if bit else (PUT, None, 0, 1)
    if pc in (FIRST_WEST, WEST):
        return (EAST, REST, 0, 13) if here else (pc+1, None, -1, 1)
    if pc in (FIRST_WY, WY):
        return pc+1, None, -1, 1
    if pc in (FIRST_WY2, WY2):
        return pc-2, None, -1, 570 if pc == FIRST_WY2 else 284
    if pc == EAST:
        return (HALF, None, 1, 1) if bit else (WEST, None, 0, 9)
    if pc == HALF:
        return (STOP, None, 0, 1) if bit else (EX, None, 1, 1)
    if pc == EX:
        return EX2, None, 1, 1
    if pc == EX2:
        return EAST, None, 1, 283
    if pc != STOP:
        raise ValueError("unknown pc")
    return STOP, None, 0, 1


def tick(w, bit):
    pc, act, wait, r, s, phase = w
    if not wait:
        pc, cmd, act, wait = route(pc, bit, r == s)
        if r == s:
            if cmd == START:
                phase = 0
            elif cmd == REST:
                phase = -22
    if phase != IDLE:
        s -= phase == 0
        phase = phase+1 if phase < 0 else (phase+1) % 3
    return Watch(pc, act if wait > 1 else 0, wait-1, r+act, s, phase)


def observe(row, depth, through, change=None):
    """Read local bits and coincidences on the actual trajectory. No source state."""
    w = Watch()
    events = []
    first = None
    for t in range(through+1):
        zero = depth-t
        if t == change:
            row ^= 1 << (zero+8)
        if row >> (zero-2) & 15 == 12 and first is None:
            first = t
        bit = None
        if not w.wait and w.pc in OFFSET:
            bit = row >> (zero+w.reader+OFFSET[w.pc]) & 1
        nxt = tick(w, bit)
        if not w.wait and w.pc != STOP:
            events.append(Event(t, w, bit, nxt.pc))
        w, row = nxt, step(row)
    return Result(tuple(events), first, through, change)


def endpoint(x, q, j):
    return 858*x+65+1144*(q << j)+22*j


def replay(x, y, j=0, flip=False):
    """Check the observer trace with an independent ordinary two-counter machine."""
    if min(x, y, j) < 0 or (flip and y <= x):
        raise ValueError("expected natural inputs, and X < Y if flipping a return")
    halt = 858*y+26
    last = endpoint(x, y-x, j) if x < y else halt
    through = last+16 if x < y else halt
    depth = through+2
    result = observe(encode(x, y, depth), depth, through, last if flip else None)

    state = State(CHECK_Y, x, y)
    for e in result.events:
        if e.tick == result.change:
            if state != State(EAST, 2*((y-x) << j), 0):
                raise AssertionError(("injection", e, state))
            state = state._replace(y=1)
        after = state.step(TABLE)
        if (e.w.pc, e.next_pc) != (state.pc, after.pc):
            raise AssertionError(("instruction", e, state, after))
        state = after
    expected = halt if y <= x else through if flip else None
    if result.first != expected or (state.pc == STOP) != (expected is not None):
        raise AssertionError(("alarm", result.first, expected, state))
    if x < y and not any(e.tick == last and e.w.pc == EAST and e.w.reader == 0
                         and e.bit == int(flip) for e in result.events):
        raise AssertionError(("missing return", last))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--index", type=int, default=0, help="zero-based eastern return")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    out = replay(args.x, args.y, args.index, args.flip)
    print("instructions", len(out.events), "checked through", out.through,
          "intervention", out.change, "first 0011", out.first)
    for e in out.events:
        if (e.w.pc in (CHECK_X, CHECK_Y, COLLECT) or e.next_pc in (STOP, EAST)
                and e.w.pc != EX2 or e.w.pc == EAST and e.w.reader == 0):
            print(e.tick, "pc", e.w.pc, "reader", e.w.reader, "walker", e.w.scout,
                  "bit", e.bit, "next", e.next_pc)
