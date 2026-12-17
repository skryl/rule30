"""Run two natural counters and check the stationary branch in Rule30.Two.Unary."""
import argparse
from typing import NamedTuple

from research.double.live.double_live import detector, install, probe
from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.two.compare.two_compare import evolve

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


def _snapshot(i, j, t, strict):
    n, phase = divmod(t, 64)
    if n <= min(i, j):
        if phase == 0:
            return State("x", i-n, j-n)
        if phase == 2:
            return State("check" if n == i else "y", max(i-n-1, 0), j-n)
    if phase == 59 and n >= min(i, j):
        if j < i:
            return State("growY", i-j-1, n-j)
        if (i < j) != strict:
            return State("growX", n-i, max(j-i-1, 0))
        if n == i:
            return State("stop", 0, max(j-i-1, 0))
    return None


def decode(row, *, strict=False, width=0, backend="auto"):
    """Read one present row at any instruction, or None between instructions.

    The initial right payload has the given bit length. No input values
    or instruction count are used. The patch length bounds the search
    for both ends, even when the input included leading padding.
    """
    if width < 0 or "1" in row.right or "1" not in row.data:
        raise ValueError("expected a finite right edge and nonnegative payload width")
    edge = row.start+row.data.rindex("1")
    t = edge-width
    if t < 0:
        raise ValueError("edge precedes the initial payload")
    if t % 64 not in (0, 2, 59):
        return None
    # In the moving frame each output bit of the inverse depends only on
    # the current suffix. Try larger suffixes until both holes appear.
    bound = max(1, (len(row.data)+2*t)//64+1)
    fuel = 1
    while True:
        last = 64*fuel+59
        suffix = cone(row, t-last, edge+1)
        seed = Row(inverse(t, suffix, backend) if t else suffix, -last)
        _, bits = sample(seed, [(64*n+d, 0, 1) for n in range(1, fuel+1)
                                for d in (57, 59)], backend)
        if "1" in bits[::2] and "1" in bits[1::2]:
            i, j = (bits[a::2].index("1") for a in (0, 1))
            return _snapshot(i, j, t, strict)
        if fuel >= bound:
            raise ValueError("expected both unary streams to terminate")
        fuel = min(bound, 2*fuel)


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
