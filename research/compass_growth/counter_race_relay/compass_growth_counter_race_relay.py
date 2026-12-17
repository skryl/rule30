"""Protected DEC Y read, ordinary two-way transfers and a fixed 65-cell alarm.

The standard replay keeps the exact rays used by the station and the
flight. Pass --full to include the west receiver and inspect the alarm on
every tick through its reporting window. The all-time proof is in Lean.
"""
import argparse
from functools import lru_cache
from itertools import chain, repeat
from typing import NamedTuple

from research.compass_growth.counter_race_chase.compass_growth_counter_race_chase import Pair, Point, command, meeting, walk
from research.forward_loom.balance.forward_loom_balance import west
from research.forward_loom.escort.forward_loom_escort import PATTERN, inverse
from research.forward_loom.scale.forward_loom_scale import MARK, install
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


# PCs 2 and 3 are X debits with alternating parity, 4 and 5 their credits.
# PCs 6 and 7 are bonus credits, 8 through 11 the two growing directions.
DOWN, CREDIT, EVEN, ODD, GIVE0, GIVE1, MORE_Y, MORE_X, X, Y, TO_Y, TO_X, STOP = range(13)
TABLE = (
    ("decY", CREDIT, EVEN), ("incX", DOWN),
    ("decX", GIVE0, STOP), ("decX", GIVE1, MORE_Y),
    ("incY", ODD), ("incY", EVEN),
    ("incY", Y), ("incX", X),
    ("decX", TO_Y, MORE_Y), ("decY", TO_X, MORE_X),
    ("incY", X), ("incX", Y), ("halt",),
)


class Layout(NamedTuple):
    row: int
    ray: int
    port: int
    launch: int
    release: int
    report: int
    end: int | None


class Flight(NamedTuple):
    pins: tuple
    bit: int
    reports: tuple | None


class Watch(NamedTuple):
    pc: int = DOWN
    wait: int = 0
    src: Pair = Pair()
    dst: Pair = Pair()


class Event(NamedTuple):
    tick: int
    watch: Watch
    next_pc: int


class Result(NamedTuple):
    events: tuple
    meets: tuple
    flight: Flight


@lru_cache(maxsize=4)
def receiver(guards):
    """Literal western inverse for a shared release. The pin is left out."""
    panel, pin, phase, stop = install("01"*guards + "1", guards, 0)
    lower, depth = west(phase, stop, 0)
    width = pin + stop + depth
    return (panel << depth) | lower, width, pin, stop + depth - 64


def encode(y, budget=None, full=False):
    """Build the required portion of a finite input in ray coordinates."""
    n, digit = divmod(y, 2)
    m = n if budget is None else budget
    if not 0 <= n <= m:
        raise ValueError("expected 0 <= y <= 2*budget + 1")
    launch = 22*n
    release = 22*m+6
    guards = (release+18)//35
    pin = 25897+49464*guards
    d = release-launch
    report = release+82472+164529*guards
    if full:
        panel, width, point, last = receiver(guards)
        if pin != point:
            raise AssertionError("receiver geometry")
        low = inverse(panel, width, repeat(0, d))
        end = release+last
    else:
        low, width, end = 0, 0, None
    # At launch exactly 2d vacant rays separate the inlet from the inverse.
    ray = width+2*d
    first = 251-launch
    seed = 42 << (launch+1)
    for j in range(launch+1):
        seed |= (PATTERN >> ((first+j) % 143) & 1) << j
    seed ^= 1-digit
    trace = []
    z = seed
    for _ in range(launch):
        trace.append(z & 3)
        z = step(z)
    row = inverse(low, ray, reversed(trace)) | (seed << ray)
    return Layout(row, ray, pin+d, launch, release, report, end)


def fly(layout, flip=False, east=None):
    """One unbroken Rule 30 run, with optional counterfactual edits.

    east(j) replaces the entire field strictly east of the moving front
    at transit tick j. Such edits test only the alarm channel.
    """
    x, ray, _, launch, release, _, end = layout
    until = max(release, launch+11) if end is None else end
    pins, reports = [], []
    for t in range(until+1):
        if launch <= t <= release:
            front = ray-2*(t-launch)
            if flip and t == launch:
                x ^= 1 << front
            if east is not None:
                high = east(t-launch)
                if high < 0:
                    raise ValueError("expected nonnegative eastern field")
                x = (x & ((1 << (front+1))-1)) | (high << (front+1))
            current = x >> front & 1
            if t == launch:
                bit = current
            if current != bit:
                raise AssertionError(("lost front", t))
        if t <= launch+11:
            pins.append(x >> (ray+launch-t) & 3)
        if end is not None and x >> (end-t) & ((1 << 65)-1) == MARK:
            reports.append(t)
        x = step(x)
    return Flight(tuple(pins), bit, None if end is None else tuple(reports))


def kick(team):
    if team.scout == Point():
        return Pair(Point(0, "outward"), team.courier)
    return team


def station(w, pins):
    """Only two raw cells, local commands and the scout's presence."""
    pc, wait, src, dst = w
    if wait:
        wait -= 1
    elif pc == DOWN:
        if pins & 1:
            src, dst, pc = dst, src, EVEN
        else:
            pc = CREDIT
    elif pc == CREDIT:
        if pins & 2:
            dst, pc, wait = kick(dst), DOWN, 9
    elif pc in (EVEN, ODD, X, Y):
        if src.scout.place == 0:
            src = command(src, "reset")
            pc = {EVEN: STOP, ODD: MORE_Y, X: MORE_Y, Y: MORE_X}[pc]
        else:
            src = command(src, "start")
            pc = {EVEN: GIVE0, ODD: GIVE1, X: TO_Y, Y: TO_X}[pc]
    elif pc in (GIVE0, GIVE1, TO_Y, TO_X):
        dst = kick(dst)
        pc, wait = {GIVE0: ODD, GIVE1: EVEN, TO_Y: X, TO_X: Y}[pc], 9
    elif pc in (MORE_X, MORE_Y):
        src, dst = kick(dst), src
        pc, wait = (X if pc == MORE_X else Y), 10
    elif pc != STOP:
        raise ValueError("unknown pc")
    return Watch(pc, wait, walk(src), walk(dst))


def observe(signal, legs=2):
    """End logging at STOP or after a requested number of growing legs."""
    if legs < 0:
        raise ValueError("negative leg count")
    w = Watch()
    events, meets = [], []
    for t, pins in enumerate(chain(signal.pins, repeat(None))):
        if not w.wait and w.pc in (DOWN, CREDIT) and pins is None:
            raise ValueError("missing raw station sample")
        if meeting(w.src):
            meets.append((t, w.src.scout.place))
        nxt = station(w, pins)
        if not w.wait:
            events.append(Event(t, w, nxt.pc))
            if w.pc == STOP or (w.pc in (MORE_Y, MORE_X) and not legs):
                return Result(tuple(events), tuple(meets), signal)
            if w.pc in (MORE_Y, MORE_X):
                legs -= 1
        w = nxt


def replay(y, budget=None, flip=False, legs=2, full=False):
    layout = encode(y, budget, full)
    out = observe(fly(layout, flip), legs)
    # The source interpreter and predicted timing are used only after the run.
    actual = y ^ int(flip)
    c = State(DOWN, 0, actual)
    for event in out.events:
        following = c.step(TABLE)
        if (c.pc, following.pc) != (event.watch.pc, event.next_pc):
            raise AssertionError(("source", event.tick, c, event))
        c = following
    if out.flight.bit != 1-actual % 2:
        raise AssertionError("inlet")
    if full:
        expected = () if actual % 2 else (layout.report,)
        if out.flight.reports != expected:
            raise AssertionError(("stationary trace", out.flight.reports, expected))
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int)
    parser.add_argument("--budget", type=int)
    parser.add_argument("--legs", type=int, default=2)
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    result = replay(args.y, args.budget, args.flip, args.legs, args.full)
    print("received", result.flight.bit, "reports", result.flight.reports)
    print("meetings", result.meets)
    print("last recorded visit", result.events[-1])
