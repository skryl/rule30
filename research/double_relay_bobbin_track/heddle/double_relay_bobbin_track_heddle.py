"""Heddle. Eleven ordinary Rule 30 ticks for a stationary feedback loop."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
import re

from research.flare.first.flare_first import bit, packed, step
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Code:
    base: int
    inputs: tuple[int, int, int]
    table: int           # bit a+2*b
    inverted: bool       # complement the third input before OR


CODES = (
    Code(0x20C, (6, 7, 10), 0x1, True),
    Code(0x121, (4, 5, 6), 0xE, True),
    Code(0x645, (5, 7, 10), 0xE, False),
    Code(0x472, (2, 4, 11), 0x9, True),
    Code(0x1CB2, (2, 4, 10), 0x9, False),
    Code(0x224, (2, 5, 8), 0xB, True),
    Code(0x424, (2, 5, 11), 0xB, False),
)
LANE = (2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1)
LEFT = "".join(str(bit(95 - i)) for i in range(143))


def install(east="", right="0"):
    """The first free site is 2, including the register itself."""
    return Row("10001" + binary(east), -3, LEFT, right)


def board(mode, a, b, c, east="", right="0"):
    """Place three literal cells in a 23-cell field beginning at site 2."""
    if mode not in range(len(CODES)) or not {a, b, c} <= {0, 1}:
        raise ValueError("expected mode 0..6 and three binary inputs")
    k = CODES[mode]
    z = k.base + sum(v << (j-2) for j, v in zip(k.inputs, (a, b, c)))
    return install(packed(z, 23) + east, right)


def combine(i, a, b):
    if i in (0, 1):
        return 1 - (a | b)
    if i in (2, 4, 6):
        return 1 - a
    if i in (3, 5, 7):
        return 1 - (a & b)
    if i == 10:
        return a ^ b
    return a


def answers(column):
    """No timing input, phase test or startup suppression."""
    return tuple((i, int(v)) for i, v in enumerate(binary(column))
                 if column[max(0, i-3):i] == "110"
                 or column[max(0, i-8):i] == "10001000")


@dataclass(frozen=True)
class History:
    column: str
    raw: str
    register: str
    decoded: tuple[tuple[int, int], ...]


def replay(row, ticks, *, edit=None):
    """Exact backward light cone. Optionally overwrite site 2 just once.

    The diagnostic edit is a pair (turn, bit) and acts at tick 11*turn.
    The observer keeps the entire history across that change.
    """
    if ticks < 0:
        raise ValueError("negative horizon")
    if edit is not None:
        n, v = edit
        if not 0 <= 11*n <= ticks or v not in (0, 1):
            raise ValueError("edit outside the horizon or nonbinary")
    # The observed strip is -4 through 5. The low packed bit labels
    # the left end of the remaining expanding past cone.
    z = sum(row[j] << (j+4+ticks) for j in range(-4-ticks, 6+ticks))
    column, raw, register = [], [], []
    for t in range(ticks+1):
        if edit is not None and t == 11*n:
            z ^= (((z >> (ticks-t+6)) & 1) ^ v) << (ticks-t+6)
        u = (z >> (ticks-t)) & 1023
        phase = t % 11
        if not phase and u % 64 != 35:
            raise AssertionError(("western control at return", t, u))
        a = (u >> (4 + LANE[phase])) & 1
        b = (u >> 7) & 1
        if t and not (edit is not None and t == 11*n) and a != expect:
            raise AssertionError(("register at", t, a, expect))
        expect = combine(phase, a, b)
        column.append(str((u >> 6) & 1))
        raw.append(str(b))
        register.append(str(a))
        z = step(z)
    col = "".join(column)
    heard = answers(col)
    if heard != tuple((t, int(col[t])) for t in range(11, ticks+1, 11)):
        raise AssertionError(("missed or extra mark", heard))
    return History(col, "".join(raw), "".join(register), heard)


def certify():
    """Regenerate the masks with a fresh unconstrained bit every tick."""
    path = REPO_ROOT.joinpath("Rule30") / "DoubleRelayBobbinTrackHeddle.lean"
    lean = path.read_text()
    masks = [int(v, 16) for v in re.findall(r"=> (0x[0-9a-f]+)", lean)]
    pad = [1, 2, 2, 2, 2, 3, 1, 6, 3, 4, 7]
    if len(masks) != 11:
        raise AssertionError("expected eleven masks")
    states = set(range(2, 64, 4))
    sizes = []
    for t, m in enumerate(masks):
        if sum(1 << u for u in states) != m:
            raise AssertionError(("mask mismatch", t))
        sizes.append(len(states))
        out = set()
        for v in states:
            for r in (0, 1):
                u = (r << 10) | (v << 4) | (pad[t] << 1) | bit(95+39*t)
                y = step(u)
                if (bit(94+39*t) ^ (u & 1 | (u >> 1) & 1)) != bit(95+39*(t+1)):
                    raise AssertionError(("western escape", t, v, r))
                if y % 8 != pad[(t+1) % 11]:
                    raise AssertionError(("boundary mismatch", t, v, r))
                g = combine(t, (v >> LANE[t]) & 1, (v >> 3) & 1)
                w = (y >> 3) & 63
                if ((w >> LANE[(t+1) % 11]) & 1) != g:
                    raise AssertionError(("gate mismatch", t, v, r))
                out.add(w)
        states = out
    if not states <= set(range(2, 64, 4)):
        raise AssertionError("the strip does not reset")
    return tuple(sizes)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("inputs", nargs="?", default="001")
    p.add_argument("--mode", type=int, choices=range(7), default=0)
    p.add_argument("--rounds", type=int, default=8)
    p.add_argument("--east", default="")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if len(binary(args.inputs)) != 3 or args.rounds < 2:
        p.error("supply three binary digits and at least two rounds")
    if args.check:
        print("verified mask sizes", certify())
    x = board(args.mode, *map(int, args.inputs), east=args.east)
    h = replay(x, args.rounds*11)
    j = replay(x, args.rounds*11, edit=(1, 1-int(h.column[11])))
    print("input sites", CODES[args.mode].inputs)
    print("site 2", h.column)
    print("registered answers", h.decoded)
    print("after changing only site 2 at tick 11", j.decoded)


if __name__ == "__main__":
    main()
