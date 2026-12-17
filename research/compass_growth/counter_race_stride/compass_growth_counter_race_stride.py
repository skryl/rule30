"""A single moving reader in a fixed-speed frame and a one-column STOP sensor.

The reader runs on a sheared panel with each physical cell repeated
three times. An independent ordinary Rule 30 evolution checks every
sample, the physical detector and the stationary site-7 delay line.
"""

import argparse
from collections import deque
from typing import NamedTuple

from research.compass_growth.counter_race_march.compass_growth_counter_race_march import (
    CHECK_X, CHECK_Y, COLLECT, EAST, EX, EX2, FIRST_PUT, FIRST_WEST,
    FIRST_WY, FIRST_WY2, HALF, PUT, STOP, TABLE, WEST, WY, WY2, encode,
)
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


DOCK, LEFT, RIGHT, STILL = 0, -2, 4, 1
TAPS = {CHECK_X: 4, CHECK_Y: 2, FIRST_PUT: 4, COLLECT: 25, PUT: 25}
SPREAD = tuple(sum((7 << (3*k)) for k in range(8) if v >> k & 1).to_bytes(3, "little")
               for v in range(256))


class Watch(NamedTuple):
    pc: int = CHECK_Y
    fresh: bool = False
    lane: int = DOCK
    wait: int = 25
    u: int = -2


class Event(NamedTuple):
    tick: int
    w: Watch
    site: int
    bit: int | None
    next_pc: int


class Result(NamedTuple):
    events: tuple
    first: int | None
    breaks: tuple
    reports: tuple
    through: int
    change: int | None


class Column:
    """One bit per ordinary tick. No clock, position or operands as arguments."""

    def __init__(self):
        self.delay = deque(maxlen=11)
        self.mode = "seek"
        self.wait = 0

    def feed(self, bit):
        if len(self.delay) < 11:
            self.delay.append(bit)
            return False, False
        changed = bit != self.delay[0]
        self.delay.append(bit)
        report = False
        if self.mode == "seek":
            if changed:
                self.mode = "look"
        elif self.mode == "look":
            self.mode = "judge"
        elif self.mode == "judge":
            self.mode, self.wait = ("due", 10) if changed else ("skip", 16)
        elif self.mode in ("due", "skip"):
            if self.wait:
                self.wait -= 1
            elif self.mode == "skip":
                self.mode = "listen"
            else:
                self.mode, report = "spent", True
        elif self.mode == "listen" and changed:
            self.mode, report = "spent", True
        return changed, report


def panel(row):
    data = row.to_bytes((row.bit_length()+7)//8, "little")
    return int.from_bytes(b"".join(SPREAD[u] for u in data), "little")


def move(screen):
    """Tripled bits in the frame's own right-moving packed coordinates."""
    return screen ^ ((screen >> 3) | (screen >> 6))


def offset(w):
    if w.pc in (EAST, HALF):
        return -3 if w.fresh else 8
    return TAPS.get(w.pc)


def route(pc, fresh, here, bit):
    """Output PC, first-group flag, velocity and instruction length."""
    if pc == CHECK_Y:
        return (CHECK_X, False, DOCK, 27) if bit else (STOP, False, DOCK, 1)
    if pc == CHECK_X:
        return (CHECK_Y, False, DOCK, 831) if bit else (FIRST_PUT, False, LEFT, 1)
    if pc == FIRST_PUT:
        return (FIRST_PUT, False, STILL, 1) if bit else (COLLECT, False, RIGHT, 262)
    if pc == COLLECT:
        return (FIRST_WEST, False, RIGHT, 25) if bit else (PUT, False, RIGHT, 1)
    if pc == PUT:
        return (COLLECT, False, RIGHT, 285) if bit else (PUT, False, STILL, 1)
    if pc in (FIRST_WEST, WEST):
        return (EAST, True, RIGHT, 11) if here else (pc+1, fresh, LEFT, 1)
    if pc in (FIRST_WY, WY):
        return pc+1, fresh, LEFT, 1
    if pc in (FIRST_WY2, WY2):
        return pc-2, False, LEFT, (570 if pc == FIRST_WY2 else 284)-11*fresh
    if pc == EAST:
        return (HALF, fresh, RIGHT, 1) if bit else (WEST, True, LEFT, 11)
    if pc == HALF:
        return (STOP, False, STILL, 1) if bit else (EX, fresh, RIGHT, 1)
    if pc == EX:
        return EX2, fresh, RIGHT, 1
    if pc == EX2:
        return EAST, False, RIGHT, 283-11*fresh
    if pc != STOP:
        raise ValueError("unknown pc")
    return STOP, False, STILL, 1


def tick(w, bit):
    pc, fresh, lane, wait, u = w
    if wait == 0:
        pc, fresh, lane, wait = route(pc, fresh, u == 0, bit)
    return Watch(pc, fresh, lane if wait > 1 else DOCK, wait-1, u+lane), lane


def observe(row, depth, through, change=None):
    """Advance both representations. Only the panel feeds the moving reader."""
    screen = panel(row)
    origin = -3*depth-2
    w = Watch()
    sensor = Column()
    events, breaks, reports = [], [], []
    first = None
    for t in range(through+1):
        zero = depth-t
        if t == change:
            row ^= 1 << (zero+8)
            screen ^= 7 << (3*(zero+8))
        if row >> (zero-2) & 15 == 12 and first is None:
            first = t
        different, report = sensor.feed(row >> (zero+7) & 1)
        if different:
            breaks.append(t)
        if report:
            reports.append(t)
        bit = None
        if w.wait == 0 and w.pc != STOP:
            index, residue = divmod(w.u-origin, 3)
            if residue:
                raise AssertionError(("unaligned", t, w))
            j = offset(w)
            if j is not None:
                bit = screen >> (w.u+3*j-origin) & 1
                if bit != row >> (index+j) & 1:
                    raise AssertionError(("frame", t, w))
        nxt, lane = tick(w, bit)
        if w.wait == 0 and w.pc != STOP:
            events.append(Event(t, w, index-zero, bit, nxt.pc))
        # The shift of packed coordinates is independent of the reader's
        # direction after release. The controller has no access to origin.
        origin += 3+(lane != DOCK)
        w, row, screen = nxt, step(row), move(screen)
    return Result(tuple(events), first, tuple(breaks), tuple(reports), through, change)


def endpoint(x, q, j):
    return 858*x+54+1144*(q << j)


def replay(x, y, j=0, flip=False):
    if min(x, y, j) < 0 or (flip and y <= x):
        raise ValueError("expected natural inputs, and X < Y for a return edit")
    halt = 858*y+26
    last = endpoint(x, y-x, j) if x < y else halt
    through = last+30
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
    if x < y and not any(e.tick == last and e.w.pc == EAST and e.site == 0
                         and e.bit == int(flip) for e in result.events):
        raise AssertionError(("missing return", last))
    expected = halt if y <= x else last+16 if flip else None
    reports = (halt,) if y <= x else (last+2,) if flip else ()
    if result.first != expected or result.reports != reports or (state.pc == STOP) != bool(reports):
        raise AssertionError(("alarm", result.first, result.reports, state))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    trial = replay(args.x, args.y, args.index, args.flip)
    print("instructions", len(trial.events), "through", trial.through, "edit", trial.change)
    print("site 7 first mismatches", trial.breaks[:2], "STOP", trial.reports, "first 0011", trial.first)
    for e in trial.events:
        if e.next_pc == STOP or (e.w.pc in (FIRST_WEST, WEST) and e.w.u == 0) or (
                e.w.pc == EAST and e.site == 0):
            print(e.tick, "pc", e.w.pc, "position", e.w.u, "physical site", e.site,
                  "bit", e.bit, "next", e.next_pc)
