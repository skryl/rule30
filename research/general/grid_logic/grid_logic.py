"""Direct Rule 30 replay of the fixed-site truth tables and their handoffs.

Run with python -m research.general.grid_logic.grid_logic. The witness files
supply initial tape bits only. Neither results nor intermediate cells are loaded.
"""

import argparse
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
import re

from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


@dataclass(frozen=True)
class Mode:
    arity: int
    width: int
    tick: int

    @property
    def inputs(self):
        return 1 << self.arity

    @property
    def keys(self):
        return 1 << self.inputs


MODES = {
    "output": Mode(4, 23, 33),
    "address": Mode(4, 22, 34),
    "guard": Mode(4, 38, 48),
    "literal": Mode(4, 38, 48),
    "twin": Mode(2, 29, 39),
    "three": Mode(3, 38, 48),
    "twice": Mode(4, 40, 49),
}
ROOT = Path(__file__).resolve().parents[3] / "Rule30"


@cache
def columns(mode):
    """Each row in the certificate is one column of all the program words."""
    path = ROOT / f"GridLogic{mode.title()}Code.lean"
    rows = re.findall(r"^ +\| (\d+) => (0x[\da-f]+|0)$", path.read_text(), re.M)
    config = MODES[mode]
    if not rows or len(rows) > config.width:
        raise ValueError(f"unexpected number of columns in {path}")
    planes = [0] * config.width
    for index, (j, digits) in enumerate(rows):
        plane = int(digits, 0)
        if index != int(j) or plane.bit_length() > config.keys:
            raise ValueError(f"invalid program column {index} in {path}")
        planes[index] = plane
    return tuple(planes)


def program(mode, key):
    """Return the low-address-first program toggles at -10, -11, ..."""
    if not 0 <= key < MODES[mode].keys:
        raise ValueError("truth table key outside range")
    return "".join(str(word >> key & 1) for word in columns(mode))


def data(mode, assignment):
    if not 0 <= assignment < MODES[mode].inputs:
        raise ValueError("assignment outside range")
    return f"{assignment:04b}"[::-1]


def install(mode, key, assignment, tail=""):
    b = data(mode, assignment)
    return g.packet(0, b[:3], b[3] + program(mode, key) + tail)


def stage(mode, key, assignment, tail=""):
    t = MODES[mode].tick
    return next(g.run(install(mode, key, assignment, tail), t, -8, 10)).advance(t)


def parallel(mode, assignment, tail="", west=-1, east=4):
    """Evolve a single exact cone per truth table, packed across tables."""
    config = MODES[mode]
    mask = (1 << config.keys) - 1
    b = data(mode, assignment)
    base = g.packet(0, b[:3], b[3] + "0" * config.width + tail)
    lo, hi = west - config.tick, east + config.tick
    row = [mask if base(i) else 0 for i in range(lo, hi + 1)]
    for j, plane in enumerate(columns(mode)):
        i = -10 - j
        if lo <= i <= hi:
            row[i - lo] ^= plane
    return gp.evolve(row, config.tick)


def more_than_half_or_equal(events, mask):
    """Bit k survives if at least half its input assignments set bit k."""
    counts = [mask] + [0] * (len(events) // 2)
    for z in events:
        for i in range(len(counts) - 1, 0, -1):
            counts[i] |= z & counts[i - 1]
    return counts[-1]


def tails(mode):
    digits = {"literal": 1, "twin": 2, "three": 1, "twice": 3}.get(mode, 0)
    return tuple(map("".join, product("01", repeat=digits)))


def toggle_cell(row, i, mask):
    copy = row.copy()
    copy[i] ^= mask
    return copy


def check_twice(s, mask):
    """Replay the three physical arguments and all three sensitivity tests."""
    f = gp.toggle_word(16, s)
    first, final, reach, stopped = {}, {}, {}, {}
    for tail in tails("twice"):
        q, r, u = map(int, tail)
        x = parallel("twice", s, tail, -3, 7)
        y = gp.evolve(x, 2)
        z = gp.evolve(y, 2)
        if x[4] != f or (x[5] | x[6]) != mask or (y[3] | y[4]) != mask:
            raise AssertionError(("two links", s, tail))
        if y[2] ^ gp.evolve(toggle_cell(x, 4, mask), 2)[2] != mask:
            raise AssertionError(("first intervention", s, tail))
        if z[0] ^ gp.evolve(toggle_cell(y, 2, mask), 2)[0] != mask:
            raise AssertionError(("second intervention", s, tail))
        first[q, r, u] = y[2] ^ (mask * q)
        final[q, r, u] = z[0] ^ (mask * u)
        reach[q, r, u] = z[0] ^ gp.evolve(toggle_cell(x, 4, mask), 4)[0]
        stopped[q, r, u] = mask ^ (z[1] | z[2])
    if len(set(first.values())) != 1:
        raise AssertionError(("first polarity", s))
    for q, r in product(range(2), repeat=2):
        if final[q, r, 0] != final[q, r, 1]:
            raise AssertionError(("target digit", s))
    if final[0, 0, 0] ^ final[0, 1, 0] ^ final[1, 0, 0] ^ final[1, 1, 0] != mask:
        raise AssertionError(("nonlinear product", s))
    for u in range(2):
        found = 0
        for q, r in product(range(2), repeat=2):
            if reach[q, r, u] | reach[1 - q, r, u] | reach[q, 1 - r, u] != mask:
                raise AssertionError(("four-tick response", s, q, r, u))
            if found & stopped[q, r, u]:
                raise AssertionError(("multiple stops", s))
            found |= stopped[q, r, u]
        if found != mask:
            raise AssertionError(("missing stop", s))


def check(mode):
    """Check every function on every assignment and the relevant suffixes."""
    config = MODES[mode]
    mask = (1 << config.keys) - 1
    if mode == "twice":
        if columns(mode)[-1] != mask:
            raise AssertionError("missing common spacer at -49")
        for s in range(config.inputs):
            check_twice(s, mask)
        return config.keys * config.inputs * len(tails(mode))
    immediate = []
    for s, tail in product(range(config.inputs), tails(mode)):
        f = gp.toggle_word(config.inputs, s)
        row = parallel(mode, s, tail)
        a, b, c, d, e, h = row
        if mode == "address":
            good = e == f ^ mask
        elif mode == "guard":
            good = (c, d) == (f, 0)
        elif mode == "literal":
            q = mask if tail == "1" else 0
            good = (c, b ^ (c | d)) == (f, f ^ q)
            if tail == "0":
                immediate.append(mask ^ d)
        elif mode == "twin":
            q, r = (mask if v == "1" else 0 for v in tail)
            good = (a, b, c, d, e, e | h) == ((q | f) ^ r, q, f, 0, f, f)
            good &= gp.evolve(row, 2) == [f ^ q ^ r, q]
        elif mode == "three":
            q = mask if tail == "1" else 0
            good = (b, c, d, e) == (q, f, 0, f)
            good &= gp.evolve(row, 1)[1:3] == [f ^ q, 0]
        else:
            good = c == f
        if not good:
            raise AssertionError((mode, s, tail))
    if immediate and more_than_half_or_equal(immediate, mask) != mask:
        raise AssertionError("a literal program has fewer than eight direct links")
    return config.keys * config.inputs * len(tails(mode))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=MODES, default="twin")
    parser.add_argument("--key", type=lambda s: int(s, 0), default=8)
    parser.add_argument("--assignment", type=int, default=3)
    parser.add_argument("--tail", default="10110")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        for mode in MODES:
            print(f"{mode:10} {check(mode):10,d} runs")
        return
    x = stage(args.mode, args.key, args.assignment, args.tail)
    cfg = MODES[args.mode]
    print("Data toggles", data(args.mode, args.assignment))
    print("Program toggles", program(args.mode, args.key))
    print("Fresh toggles", args.tail)
    print("Truth table entry", args.key >> args.assignment & 1)
    print("Tick   sites 0 1 2 3   sensitivity at 1 after 1, 2, 4 ticks")
    for i in range(5):
        changes = tuple(x.advance(t)[1] ^ x.flip(1).advance(t)[1] for t in (1, 2, 4))
        print(f"{cfg.tick + i:4}        {x[0]} {x[1]} {x[2]} {x[3]}   {changes}")
        x = x.step()


if __name__ == "__main__":
    main()
