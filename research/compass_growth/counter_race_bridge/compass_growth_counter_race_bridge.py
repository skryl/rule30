"""One Y wave for both a split-input comparison and the moving difference.

The reader sees only its own three cells and pebble coincidences. Every
raw sample is read from ordinary Rule 30. The default run drops the
unused lower rays. --full checks the stationary detector too. Its cost
grows quickly with the western budget. --budget 0 is useful when X=0.
"""
import argparse
from functools import lru_cache
from itertools import repeat
from typing import NamedTuple

from research.compass_growth.counter_race_relay.compass_growth_counter_race_relay import receiver
from research.forward_loom.escort.forward_loom_escort import PATTERN, inverse
from research.forward_loom.scale.forward_loom_scale import MARK
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


START, PAIR, LAST, COLLECT, PAY, X, Y, GIVE_Y, GIVE_X, MORE_Y, MORE_X, STOP = range(12)
TABLE = (
    ("decX", PAIR, LAST), ("decY", START, STOP),
    ("decY", PAY, STOP), ("decY", PAY, X), ("incX", COLLECT),
    ("decX", GIVE_Y, MORE_Y), ("decY", GIVE_X, MORE_X),
    ("incY", X), ("incX", Y), ("incY", Y), ("incX", X), ("halt",),
)


class Layout(NamedTuple):
    row: int
    ray: int
    port: int
    launch: int
    release: int
    report: int
    end: int | None


class Watch(NamedTuple):
    pc: int = START
    act: int = 0
    wait: int = 0
    reader: int = 0
    left: int = 0
    right: int = 0


class Event(NamedTuple):
    tick: int
    w: Watch
    read: int | None
    next_pc: int


class Result(NamedTuple):
    events: tuple
    received: int
    reports: tuple | None


def periodic(start, width):
    """Increasing coordinates, packed least significant bit first."""
    period = (PATTERN | PATTERN << 143) >> (start % 143) & ((1 << 143)-1)
    bits = sum(period << j for j in range(0, width, 143))
    return bits & ((1 << width)-1)


@lru_cache(maxsize=32)
def sky(y):
    """The upper field uses Y alone. Shift its wave forward by 288 ticks."""
    width = 143*(3*y+1)+288
    row = periodic(25-288, width) | (7 << width)
    for _ in range(288):
        row = step(row)
    return row


@lru_cache(maxsize=8)
def western(x, m, companion, full):
    """Strictly below the split. Uses X and the padding budget alone."""
    launch = 858*x+1
    d = 22*m+6
    g = (880*m+24)//35
    pin = 25897+49464*g
    report = launch+d+82472+164529*g
    if full:
        panel, width, point, last = receiver(g)
        if pin != point:
            raise AssertionError("receiver geometry")
        low = inverse(panel, width, repeat(0, d))
        end = launch+d+last
    else:
        low, width, end = 0, 0, None
    # The first 2d sites west of the tap are blank at launch. Pull back
    # the lower rays using the periodic pairs beside the moving cut.
    ray = width+2*d
    patch = periodic(103-launch, launch) ^ int(companion)
    trace = (periodic(103-launch+40*t, 2) ^ int(companion)
             for t in reversed(range(launch)))
    row = inverse(low, ray, trace) | (patch << ray)
    return Layout(row, ray, pin+d, launch, launch+d, report, end)


def encode(x, y, budget=None, companion=False, full=False):
    """Budget m bounds X. For the fixed-width padded code use m >= max(X,Y)."""
    m = max(x, y) if budget is None else budget
    if not 0 <= x <= m or y < 0:
        raise ValueError("expected 0 <= X <= budget and Y >= 0")
    w = western(x, m, companion, full)
    return w._replace(row=w.row | (sky(y) << (w.ray+w.launch)))


def ticks(layout, flip=False, east=None):
    """East replacements stress only the receiver, not the reader."""
    x, ray, _, launch, release, _, end = layout
    t = 0
    while end is None or t <= end:
        if launch <= t <= release:
            front = ray-2*(t-launch)
            if flip and t == launch:
                x ^= 1 << front
            if east is not None:
                high = east(t-launch)
                if high < 0:
                    raise ValueError("negative eastern field")
                x = (x & ((1 << (front+1))-1)) | (high << (front+1))
            bit = x >> front & 1
            if t == launch:
                sample = bit
            elif bit != sample:
                raise AssertionError(("lost pulse", t))
        yield t, x, bit if t == release else None
        x = step(x)
        t += 1


def scan(layout, flip=False, east=None):
    """Read the pulse and, in full mode, the 65-site alarm on every tick."""
    reports = []
    for t, row, bit in ticks(layout, flip, east):
        if bit is not None:
            if layout.end is None:
                return bit, None
            sample = bit
        if layout.end is not None and row >> (layout.end-t) & ((1 << 65)-1) == MARK:
            reports.append(t)
    return sample, tuple(reports)


# Action 0 holds, +/-1 walks, +/-2 carries the corresponding pebble.
def route(pc, raw, left, right):
    if pc == START:
        return (PAIR if raw else LAST), 0, 1
    if pc == PAIR:
        return (STOP, 0, 1) if raw else (START, 0, 857)
    if pc in (LAST, COLLECT):
        if raw:
            return (STOP if pc == LAST else X), 0, 1
        return PAY, 2, 1
    if pc == PAY:
        return (COLLECT, 2, 285) if raw else (PAY, 0, 1)
    if pc == X:
        return (MORE_Y, 0, 1) if left else (GIVE_Y, -1, 1)
    if pc == Y:
        return (MORE_X, 0, 1) if right else (GIVE_X, 1, 1)
    if pc == GIVE_Y:
        return X, -1, 285
    if pc == GIVE_X:
        return Y, 1, 285
    if pc == MORE_Y:
        return Y, -2, 286
    if pc == MORE_X:
        return X, 2, 286
    if pc != STOP:
        raise ValueError("unknown pc")
    return STOP, 0, 1


def tick(w, raw):
    pc, act, wait, reader, left, right = w
    if not wait:
        pc, act, wait = route(pc, raw, left == reader, right == reader)
    if act == 2 and reader == right:
        right += 1
    if act == -2 and reader == left:
        left -= 1
    reader += (act > 0) - (act < 0)
    return Watch(pc, act if wait > 1 else 0, wait-1, reader, left, right)


def pins(w, row, index):
    if w.wait or w.pc >= X:
        return None
    if w.pc == START:
        return (row >> (index-4) ^ row >> (index-3)) & 1
    return row >> index & 1


def observe(layout, flip=False, legs=2):
    """Follow the moving head. No source values enter the control table."""
    if legs < 0:
        raise ValueError("negative leg count")
    w, events, t = Watch(), [], 0
    rows = ticks(layout, flip)
    reports = []
    while True:
        if t <= layout.release or w.pc < X or (layout.end is not None and t <= layout.end):
            _, row, bit = next(rows)
            if bit is not None:
                received = bit
            if layout.end is not None and row >> (layout.end-t) & ((1 << 65)-1) == MARK:
                reports.append(t)
        raw = pins(w, row, layout.ray+layout.launch+w.reader-t)
        nxt = tick(w, raw)
        if not w.wait:
            events.append(Event(t, w, raw, nxt.pc))
            if w.pc == STOP or (w.pc in (X, Y) and w.reader == (w.left if w.pc == Y else w.right)
                                and not legs):
                break
            if w.pc in (MORE_X, MORE_Y):
                legs -= 1
        w = nxt
        t += 1
    until = layout.release if layout.end is None else layout.end
    while t < until:
        t, row, bit = next(rows)
        if bit is not None:
            received = bit
        if layout.end is not None and row >> (layout.end-t) & ((1 << 65)-1) == MARK:
            reports.append(t)
    return Result(tuple(events), received, None if layout.end is None else tuple(reports))


def replay(x, y, budget=None, companion=False, flip=False, legs=2, full=False):
    if x > y or (x == y and (companion or flip)):
        raise ValueError("require X <= Y, strict for an alternate history")
    layout = encode(x, y, budget, companion, full)
    out = observe(layout, flip, legs)
    # Verify every decoded branch only after the independent replay.
    tie = x == y or (companion != flip)
    state = State(START, x, x if tie else y)
    for event in out.events:
        next_state = state.step(TABLE)
        if (state.pc, next_state.pc) != (event.w.pc, event.next_pc):
            raise AssertionError(("source", state, event))
        state = next_state
    if out.received != int(tie):
        raise AssertionError("pin")
    if full:
        expected = (layout.report,) if tie else ()
        if out.reports != expected:
            raise AssertionError(("stationary trace", out.reports, expected))
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--budget", type=int)
    parser.add_argument("--companion", action="store_true")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--legs", type=int, default=2)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    result = replay(args.x, args.y, args.budget, args.companion,
                    args.flip, args.legs, args.full)
    print("received", result.received, "reports", result.reports)
    print("observed", len(result.events), "instructions")
    print("last recorded visit", result.events[-1])
