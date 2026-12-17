"""Replay an autonomous train of two-stage NAND gates in Rule 30.

For a command CZ and the previous result G, the next result is
Z XOR NAND(C,G). The second visit has the same target and an
updated operand pair. A direct finite light cone checks either
visit, including independent diagnostic changes of the two operands
and output. This uses the short spacing of 52 turns.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.recurrent.recurrent import LEFT, _evolve
from research.general.recurrent_program.recurrent_program import BASE, CLOCK, _ground, _prepend
from research.general.rule30.rule30 import Row, binary


COMMANDS = {
    "00": (393736, 190687, CLOCK),
    "01": (403555, 458662, CLOCK + 1),
    "10": (CLOCK, CLOCK, CLOCK),
    "11": (366640, 172636, CLOCK),
}


@lru_cache(maxsize=16)
def _left(program):
    tape = ""
    for word in reversed(program):
        if word not in COMMANDS:
            raise ValueError("each instruction is a two-bit word CZ")
        for value in (CLOCK,) * 49 + COMMANDS[word][::-1]:
            tape = _prepend(value, tape)
    for _ in range(34):
        tape = _prepend(CLOCK, tape)
    size = 272 + max(0, (len(tape)-272+12237)//12238)*12238
    return (tape + _ground(size)[len(tape):])[::-1]


def seed(program, a, b):
    """Load the finite program and set raw bits at 21 and 32."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("the two inputs must be bits")
    left = _left(tuple(program))
    z = BASE | (a << 21) | (b << 32)
    return Row(left + f"{z:0256b}"[::-1], -len(left), LEFT)


@dataclass(frozen=True)
class Visit:
    i: int
    tick: int
    low_site: int
    high_site: int
    target_site: int
    control: int
    first: str
    second: str
    output_tick: int
    output_site: int
    output: int
    lamp: int


def _read(z, j, offset):
    return "".join(str((z >> (j+k)) & 1) for k in (-2, offset, -23))


def replay(row, count, edits=()):
    """Yield Z and both operands at both visits on one physical run.

    Each optional three-bit mask changes the low operand, high operand,
    and output, respectively, for the corresponding instruction.
    """
    if count < 1:
        raise ValueError("positive visit count required")
    masks = tuple(edits)
    if len(masks) > count or any(len(binary(e)) != 3 for e in masks):
        raise ValueError("at most one three-bit change mask per visit")
    last = 34 + 52 * (count-1)
    lo, hi = -19*last-54, 7*last+176
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    z = _evolve(z, 13*34)
    for i in range(count):
        n = 34 + 52*i
        j = -19*n-lo
        code = 1 ^ ((z >> (j-2)) & 1)
        late = i % 2
        dx, dy, df = map(int, masks[i] if i < len(masks) else "000")
        z = _evolve(z, 47)
        if not late:
            z ^= (dx << (j-2)) | (dy << (j+4))
        first = _read(z, j, 4)
        z = _evolve(z, 4)
        if late:
            z ^= (dx << (j-2)) | (dy << (j+2))
        second = _read(z, j, 2)
        z = _evolve(z, 14) ^ (df << (j-23))
        output = (z >> (j-23)) & 1
        dt = 19 + 4*late
        z = _evolve(z, dt)
        lamp = (z >> (j-48-6*late)) & 1
        t = 47 + 4*late
        low = t-6*n-2
        yield Visit(i, 13*n+t, low, low+6-2*late, low-21, code, first,
                    second, 13*n+65, 42-6*n, output, lamp)
        z = _evolve(z, 13*52-65-dt)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="two raw inputs")
    parser.add_argument("program", nargs="*", help="instructions CZ")
    parser.add_argument("--count", type=int, help="include these many gates")
    parser.add_argument("--edits", nargs="*", default=(), help="XYZ change masks")
    args = parser.parse_args()
    if len(binary(args.bits)) != 2:
        parser.error("expected two raw bits")
    row = seed(args.program, *map(int, args.bits))
    count = args.count if args.count is not None else len(args.program)+4
    print(" i   tick   low   high   target   C   first   second   tick   site   out   lamp")
    for v in replay(row, count, args.edits):
        print(f"{v.i:2} {v.tick:6} {v.low_site:5} {v.high_site:6} {v.target_site:8}"
              f"   {v.control}     {v.first}      {v.second} {v.output_tick:6}"
              f" {v.output_site:6}    {v.output}     {v.lamp}")
