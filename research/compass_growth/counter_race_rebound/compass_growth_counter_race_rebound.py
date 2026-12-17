"""Ternary division by repeated encounters with one Rule 30 front.

The reader uses only its finite control, a single position, and cells at
bounded offsets. Optional --cut PASS PAID changes a single sampled bit.
Every subsequent row uses ordinary Rule 30 until another requested cut.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_bridge.compass_growth_counter_race_bridge import periodic
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import field
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


ENTER, DRAIN = 0, 1
GROW, BEGIN, D0, D1, D2, CREDIT, BACK, REFILL, STOP = range(14, 23)
HOT = (0, 1, 3, 5, 9, 10)
TABLE = (
    (("decX", DRAIN, BEGIN),) +
    tuple(("decX", DRAIN+(r+1) % 13, STOP if r in HOT else GROW) for r in range(13)) +
    (("incX", GROW), ("decY", D1, STOP),
     ("decY", D1, BACK), ("decY", D2, BACK), ("decY", CREDIT, BACK),
     ("incX", D0), ("decX", REFILL, BEGIN), ("incY", BACK), ("halt",))
)
TAPS = {ENTER: 11, BEGIN: 2, D0: 29, D1: 29, D2: 29, CREDIT: 29,
        **{pc: 5 for pc in range(DRAIN, GROW)}}


class Watch(NamedTuple):
    pc: int = ENTER
    j: int = 0
    wait: int = 0
    rest: int = 0


class Event(NamedTuple):
    tick: int
    w: Watch
    bit: int | None
    control: int | None
    next_pc: int


class Change(NamedTuple):
    tick: int
    site: int
    round: int
    paid: int


class Result(NamedTuple):
    events: tuple
    changes: tuple
    first: int | None
    through: int


def encode(x, y, depth):
    """Pack sites from -depth upward. The split is immediately before 12."""
    if min(x, y, depth) < 0:
        raise ValueError("expected natural operands and depth")
    end = depth+13+429*y
    row = periodic(12-depth, end) | (7 << end)
    if x:
        row |= 1 << (depth+11)
        low = field(0, x-1, True)
        width = min(depth, len(low))
        if width:
            row &= ~(((1 << width)-1) << (depth-width))
            row |= int(low[-width:][::-1], 2) << (depth-width)
    return row


def route(pc, home, bit, control):
    """Successor, duration and displacement. The reader's only site test is -1."""
    if pc == ENTER:
        return (DRAIN, 424, 0) if bit else (BEGIN, 25, 0)
    if DRAIN <= pc < GROW:
        if bit:
            return (STOP if control else GROW), 1, 0
        return DRAIN+(pc-DRAIN+1) % 13, 11, 0
    if pc == GROW:
        return GROW, 1, 0
    if pc == BEGIN:
        return (D1, 268, 268) if bit else (STOP, 1, 0)
    if D0 <= pc <= D2:
        if bit:
            r = pc-D0
            return BACK, 17+572*r, 17-286*r
        return (CREDIT, 1, 1) if pc == D2 else (pc+1, 286, 286)
    if pc == CREDIT:
        return (D0, 285, 285) if bit else (CREDIT, 1, 0)
    if pc == BACK:
        return (BEGIN, 1, 1) if home else (REFILL, 1, -1)
    if pc == REFILL:
        return BACK, 857, -857
    if pc == STOP:
        return STOP, 1, 0
    raise ValueError("unknown pc")


def tick(w, bit, control):
    pc, j, wait, rest = w
    if wait == 0:
        pc, wait, rest = route(pc, j == -1, bit, control)
    velocity = (rest > 0)-(rest < 0)
    return Watch(pc, j+velocity, wait-1, rest-velocity)


def observe(row, depth, through, cuts=()):
    """No source state. The experimenter counts actual encounters for --cut."""
    pending = {}
    for k, i in cuts:
        if k in pending or k < 0 or i < 1:
            raise ValueError("choose at most one positive paid count per pass")
        pending[k] = i
    if depth < through+2:
        raise ValueError("not enough low rays for the stationary detector")
    w, first, probe = Watch(), None, None
    events, changes = [], []
    k, paid = -1, 0
    for t in range(through+1):
        zero = depth-t
        if probe is not None:
            site, expected = probe
            if row >> (zero+site) & 1 != expected:
                raise AssertionError(("write", t, site, expected))
            probe = None
        bit = control = None
        active = w.wait == 0 and w.pc != STOP
        if active:
            if w.pc in TAPS:
                site = w.j+TAPS[w.pc]
                bit = row >> (zero+site) & 1
            if DRAIN <= w.pc < GROW:
                control = row >> (zero+w.j+4) & 1
            if w.pc == BEGIN:
                k, paid = k+1, 0
            if D0 <= w.pc <= D2:
                paid += 1
                if pending.get(k) == paid:
                    if bit:
                        raise ValueError("cut needs a positive remaining Y")
                    del pending[k]
                    changes.append(Change(t, site, k, paid))
                    row ^= 1 << (zero+site)
                    bit = row >> (zero+site) & 1
                    probe = site+1, 0
                elif not bit:
                    probe = site+1, 1
        if first is None and row >> (zero-2) & 15 == 12:
            first = t
        nxt = tick(w, bit, control)
        if active:
            events.append(Event(t, w, bit, control, nxt.pc))
        w, row = nxt, step(row)
        if w.pc == STOP and first is not None:
            break
    if pending:
        raise ValueError("cut did not encounter the requested debit")
    return Result(tuple(events), tuple(changes), first, t)


def replay(x, y, cuts=()):
    if min(x, y) < 0:
        raise ValueError("expected natural operands")
    through = 858*y+26 if not x else 424+11*(x-1)+60
    depth = through+2
    result = observe(encode(x, y, depth), depth, through, cuts)

    # The ordinary two-counter interpreter and date checks run afterwards.
    state = State(ENTER, x, y)
    expected = 858*y+26 if not x else (444+11*(x-1) if (x-1) % 13 in HOT else None)
    changes = {c.tick: c for c in result.changes}
    for event in result.events:
        if event.tick in changes:
            c = changes[event.tick]
            if not state.y or state.x != c.paid//3 or state.pc != D0+c.paid % 3:
                raise AssertionError(("cut", c, state))
            expected -= 858*state.y
            state = state._replace(y=0)
        after = state.step(TABLE)
        if (state.pc, after.pc) != (event.w.pc, event.next_pc):
            raise AssertionError(("instruction", state, after, event))
        state = after
    if result.first != expected or (state.pc == STOP) != (expected is not None):
        raise AssertionError(("alarm", result.first, expected, state))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--cut", type=int, nargs=2, action="append", default=[],
                        metavar=("PASS", "PAID"))
    args = parser.parse_args()
    trial = replay(args.x, args.y, args.cut)
    print("instructions", len(trial.events), "through", trial.through, "first 0011", trial.first)
    for change in trial.changes:
        print(change)
    for e in trial.events:
        if e.w.pc == BEGIN or e.next_pc in (STOP, GROW) and e.w.pc != GROW or (
                D0 <= e.w.pc <= D2 and e.bit):
            print(e.tick, "pc", e.w.pc, "site", e.w.j, "bit", e.bit, "next", e.next_pc)
