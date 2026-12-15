"""Run two natural counters and check the stationary branch in Rule30.Two.Unary."""
import argparse
from typing import NamedTuple

from double_live import detector, install, probe
from orbits import sample
from rule30 import Row
from two_compare import evolve

TEST = -121


class State(NamedTuple):
    pc: str
    x: int
    y: int

    def step(self, strict=False):
        pc, x, y = self
        if pc == "x":
            return State("y", x-1, y) if x else State("check", 0, y)
        if pc == "y":
            return State("x", x, y-1) if y else State("growY", x, 0)
        if pc == "check":
            stop = (y > 0) == strict
            return State("stop" if stop else "growX", 0, max(y-1, 0))
        if pc == "growX":
            return State(pc, x+1, y)
        if pc == "growY":
            return State(pc, x, y+1)
        if pc != "stop":
            raise ValueError("invalid instruction")
        return self


def follow(pc, bit, strict=False):
    """Use only the current label, one cell, and the detector choice."""
    if pc == "x":
        return ("check" if bit else "y"), 2
    if pc == "y":
        return ("x", 62) if bit else ("growY", 57)
    if pc == "check":
        return ("stop" if bit == strict else "growX"), 57
    if pc in ("growX", "growY"):
        return pc, 64
    if pc != "stop":
        raise ValueError("invalid instruction")
    return pc, 0


def replay(x, y, ticks, *, strict=False, word=0, backend="auto"):
    """Sample a single cone. The register model only checks the observer."""
    if ticks < 0:
        raise ValueError("negative time")
    row = install(x, y, word)
    _, raw = sample(row, [(t, TEST, 3-TEST) for t in range(ticks+1)], backend)
    state = State("x", x, y)
    due = 0
    visits = []
    stop = None
    for t, cells in enumerate(raw):
        if t == due:
            bit = cells[0] == "1"
            visits.append((t, state, bit))
            pc, delay = follow(state.pc, bit, strict)
            if pc == "stop":
                stop = t+delay
            if state.pc != "stop":
                state = state.step(strict)
                if state.pc != pc:
                    raise AssertionError(("branch", t, state, pc))
                due = t+delay
        hits = cells[-67:] == detector(strict)
        if hits != (stop == t) or hits != (probe(cells[-67:]) == strict):
            raise AssertionError(("halt", t, cells[-67:], stop))
    return visits


def with_bits(row, patch):
    """Override a few specified sites of a finite patch without changing its tails."""
    data = list(row.data)
    for site, bit in patch.items():
        i = site-row.start
        if not 0 <= i < len(data):
            raise ValueError("site outside the finite patch")
        data[i] = "1" if bit else "0"
    return Row("".join(data), row.start, row.left, row.right)


def force(row, r, s, backend="auto"):
    """Run the two interventions separately from the autonomous simulation.

    At an X instruction set the equal-bit pair to r. Two ticks later
    set the Y input on the same site to s. Observe both detector words.
    """
    start = with_bits(row, {TEST: r, TEST-1: r})
    y = evolve(start, 2, backend)
    if y[TEST] != evolve(row, 2, backend)[TEST]:
        raise AssertionError("X override changed the Y instruction input")
    driven = with_bits(y, {TEST: s})
    _, data = sample(driven, [(t, -64, 67) for t in range(58)], backend)
    return [(t+2, which) for t, bits in enumerate(data)
            for which in (False, True) if bits == detector(which)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--strict", action="store_true", help="accept X < Y")
    parser.add_argument("--word", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--ticks", type=int, default=512)
    args = parser.parse_args()
    print("   tick    pc       X       Y  site -121")
    for tick, state, value in replay(args.x, args.y, args.ticks, strict=args.strict, word=args.word):
        print(f"{tick:7}    {state.pc:6} {state.x:3} {state.y:7}  {int(value)}")
