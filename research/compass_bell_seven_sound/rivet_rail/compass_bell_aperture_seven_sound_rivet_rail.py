"""Eight-tick unary instructions on a register, with a stationary 13-clock."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.rivet_pin.compass_bell_aperture_seven_sound_rivet_pin import (
    WEST, base, first, fit, packed, panel,
)
from research.compass_bell_seven_sound.rivet_tally.compass_bell_aperture_seven_sound_rivet_tally import Clock, Observation
from research.general.rule30.rule30 import Row

PLATE = 3746


def location(length, n, index=0):
    if not 0 <= index <= length:
        raise ValueError("instruction index")
    return base(8*length, n)+34+6*(length-index)


def board(ops, register=0, *, n=0, tail="0"):
    """Build from the end, using the same inverse boundary for all four opcodes."""
    if register not in (0, 1) or any(op not in ("00", "01", "10", "11") for op in ops):
        raise ValueError("expected register bit and pairs of bits")
    start = 533*(n+1)+1
    m = location(len(ops), n)
    v, width = panel(8*len(ops))
    for a, b in reversed(ops):
        v = fit(v, width, PLATE, 8)
        v |= (PLATE + 4096*int(a) + 8192*int(b)) << width
        width += 14
    if start+width != m:
        raise AssertionError("register position")
    return Row(f"{v:0{width}b}"[::-1]+str(int(register)), start, WEST, tail)


class Result(NamedTuple):
    instructions: tuple[str, ...]
    registers: tuple[int, ...]
    first_steps: tuple[int, ...]
    incoming: tuple[int, ...]
    clock: Observation


def replay(initial, length, n=0, *, through=None, edit=None):
    """Read actual cells. An optional intervention is (instruction, site role)."""
    if through is None:
        through = first(8*length, n)+19
    if through < 8*length:
        raise ValueError("include submission")
    lo = -11-through
    hi = location(length, n)+through
    row = packed(initial, lo, hi-lo+1)
    receiver = Clock()
    instructions, registers, first_steps, incoming = [], [], [], []
    at = -1
    if edit is not None:
        j, role = edit
        if role not in ("a", "b", "r", "in") or j == length and role != "r":
            raise ValueError("invalid intervention")
        at = 8*j + (7 if role == "in" else 0)
        site = location(length, n, j)+{"a": -2, "b": -1, "r": 0, "in": -5}[role]
    for t in range(through+1):
        if t == at:
            row ^= 1 << (site-lo)
        receiver.step(t, row >> (-11-lo))
        if t <= 8*length:
            i, r = divmod(t, 8)
            m = location(length, n, i)-lo
            if r == 0:
                registers.append(row >> m & 1)
                if i < length:
                    instructions.append(f"{row >> (m-2) & 3:02b}"[::-1])
            if r == 1:
                first_steps.append(row >> (m-1) & 1)
            if r == 7:
                incoming.append(row >> (m-5) & 1)
        row = (row << 1) ^ (row | (row >> 1))
    return Result(tuple(instructions), tuple(registers), tuple(first_steps),
                  tuple(incoming), receiver.result())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("instructions", nargs="*")
    parser.add_argument("--register", type=int, default=0)
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--tail", default="0")
    parser.add_argument("--edit", nargs=2, metavar=("LINK", "ROLE"))
    args = parser.parse_args()
    ops, n = args.instructions, args.distance
    initial = board(ops, args.register, n=n, tail=args.tail)
    e = args.edit
    out = replay(initial, len(ops), n, edit=(int(e[0]), e[1]) if e else None)
    print("instructions", *out.instructions)
    print("registers", *out.registers)
    print("first steps", *out.first_steps)
    print("incoming", *out.incoming)
    print("prior highs", len(out.clock.highs))
    print("first 0010", out.clock.horizontal, "first 00100", out.clock.vertical)


if __name__ == "__main__":
    main()
