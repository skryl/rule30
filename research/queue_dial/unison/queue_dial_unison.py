"""Shared launch dates and one input-free receiver for Collision.

The late bit is calculated by the moving rank dynamics on the actual
early bank. Both arms use the same receiver template. Compressed rank
and flight calculations are independent of the Lean proofs.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.queue_dial.collision.queue_dial_collision import PERIOD, build, source
from research.queue_dial.fold.queue_dial_fold import arrival
from research.queue_veto.cargo.queue_veto_cargo import respond
from research.queue_veto.parity.queue_veto_parity import walk
from research.queue_veto.wire.queue_veto_wire import age
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Plan:
    scale: int
    offset: int
    early: int
    launch: int

    @property
    def span(self):
        return self.launch+1


def plans(n, two=False):
    """Use opposite odd costs to align one or both command dates."""
    data = [source(n, b)[1:3] for b in (0, 1)]
    fees = [late//PERIOD for _, late in data]
    spacing = [(late-early)//(32*PERIOD) for early, late in data]
    result = []
    for b, (early, late) in enumerate(data):
        s = spacing[1-b] if two else fees[1-b]
        start = spacing[b]*data[1-b][0] if two else 0
        if s % 2 != 1 or late-early != spacing[b]*32*PERIOD:
            raise AssertionError("invalid rank factor")
        result.append(Plan(s, start, start+s*early, start+s*late))
    if result[0].launch != result[1].launch:
        raise AssertionError("late skew")
    if two and result[0].early != result[1].early:
        raise AssertionError("early skew")
    return tuple(result)


@lru_cache(maxsize=4)
def bank(two, b):
    """Install the actual old taps and calibrate the next live rank."""
    r = plans(0, two)[b]
    j = source(0, b)[0]
    stage, _, gaps, _, _ = build(b)
    # Either value at site zero can be used before calibration.
    stage &= ~1
    cycle = PERIOD << (j+2)
    price = age(5, "110" if b else "001")
    delay = r.scale*PERIOD*((7 << j)-price)
    stage ^= walk(stage, delay % cycle) & 1
    if walk(stage, delay % cycle) & 1 or (walk(stage, cycle//2) ^ stage) != 1:
        raise AssertionError("bad calibration")
    launched = walk(stage, (r.launch-r.early) % cycle)
    if (launched & 1) != b:
        raise AssertionError("wrong natural head")
    return r, stage, launched, sum(gaps)


def edges(a, b, backend="auto", ticks=72):
    """Physical western agreement and exact exchange for the first ticks."""
    windows = [(t, -ticks, ticks-t+1) for t in range(ticks+1)]
    readings = []
    for value, raw in enumerate((a, b)):
        row = Row(f"{raw:b}"[::-1])
        mode, clean = sample(row, windows, backend)
        _, flip = sample(row, windows, backend, flip=(0, 0))
        if any(set(line[:-1]) - {"0"} or int(line[-1]) != value for line in clean):
            raise AssertionError("spurious west signal")
        readings.append((clean, flip))
    for value in (0, 1):
        if readings[value][0][1:] != readings[1-value][1][1:]:
            raise AssertionError("swapped half-line")
    return mode


def replay(two, backend="auto"):
    """Replay first doubling, calibrated rank and actual arrival suffix."""
    rows = [bank(two, b) for b in (0, 1)]
    mode = edges(rows[0][2], rows[1][2], backend)
    result = []
    for b, (r, stage, current, width) in enumerate(rows):
        row = Row(f"{stage:b}"[::-1])
        _, collision = sample(row, [(0, width-4, 5), (1, width-3, 3),
                                    (2, width-2, 1)], backend)
        if collision != [f"0{b}00{b}", str(b)*3, "0"]:
            raise AssertionError("lost early collision")
        old = r.launch-r.early-width+2
        if not 0 < old < r.span or arrival(current, old) & 1 != b:
            raise AssertionError("missed physical site")
        arrivals = []
        for flip in (0, 1):
            tip = arrival(current ^ flip, r.span) ^ 1
            if tip & 1 != 1-(b ^ flip):
                raise AssertionError("incorrect late input")
            arrivals.append(respond(f"{tip >> 1:0359b}"[::-1], tip & 1, backend)[1:])
        result.append((r, old, tuple(arrivals)))
    return mode, result


if __name__ == "__main__":
    for both in (False, True):
        print("both" if both else "late", *replay(both))
