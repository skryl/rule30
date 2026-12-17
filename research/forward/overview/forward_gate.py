"""Literal gates and a two-tick feedback path in Rule 30.

The first operand is one physical cell. At clock k the current operand
is site -144*k, followed by 001. Each command packet selects a column
of a two-input Boolean function. A diagnostic copy can change one site
on any of the three legs of a return path.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row, binary

A = "10110010000011"
B = "10110010110000010011"
WORDS = (
    "AABAABABABABABABBABBABAAABB",  # clear
    "AABAAABAABBABBABBABBABAAABB",  # flip
    "AABAABABABABABABBBABABAAABB",  # hold
    "AABAAABAABBABBABBBABABAAABB",  # set
)
PACKETS = tuple("".join(A if c == "A" else B for c in w) for w in WORDS)
WIDTH, TICKS, SHIFT = 456, 312, -144
PATH = {"copy": (14, -8), "write": (15, -7), "return": (16, -8)}


class Sample(NamedTuple):
    tick: int
    site: int
    value: int
    copy: int
    write: int
    returned: int
    right: int


def command(gate, argument):
    """Read the two truth-table bits at input indices y and 2+y."""
    if gate not in range(16) or argument not in (0, 1):
        raise ValueError("expected a hexadecimal gate value and a binary argument")
    return ((gate >> argument) & 1) | (((gate >> (2+argument)) & 1) << 1)


def program(data, gates=None):
    binary(data)
    if gates is None:
        gates = "7" * len(data)
    if len(gates) != len(data):
        raise ValueError("supply one hex digit per bit")
    return tuple((int(g, 16), int(y)) for g, y in zip(gates, data))


def encode(instructions, initial=0, right="0"):
    """Finite patch with a repeating hold packet and default blank right tail."""
    if initial not in (0, 1):
        raise ValueError("initial operand must be 0 or 1")
    commands = "".join(PACKETS[command(*op)] for op in reversed(instructions))
    return Row(commands + f"{int(initial)}001", -len(commands), PACKETS[2][::-1], right)


def replay(instructions, initial=0, *, extra=0, flip=None, right="0"):
    """Yield every boundary, including the final one and optional hold cycles.

    flip=(k, leg) inverts a single physical cell at clock k. Returned
    samples include that inversion. No other cell is changed externally.
    """
    if extra < 0:
        raise ValueError("negative extra clock count")
    end = len(instructions) + extra
    if flip is not None and (flip[0] not in range(end + 1) or flip[1] not in PATH):
        raise ValueError("expected a valid clock index and copy, write or return")
    seed = encode(instructions, initial, right)
    # The bit at packed offset i-lo represents physical site i+t. All
    # samples are inside the exact cone of this prefix, including the one
    # on the positive ray at i=0. No periodic ring is used.
    lo = -WIDTH * end - 24
    hi = 2 * (TICKS * end + 16) + 3
    row = int("".join(str(seed[i]) for i in range(hi, lo-1, -1)), 2)
    x = initial
    for k in range(end + 1):
        base = -WIDTH*k - lo
        raw, coast = (row >> base) & 15, (row >> -lo) & 1
        assert raw == 8 + x
        if right == "0":
            assert coast == initial
        observations = []
        for dt in range(1, TICKS + 1):
            row ^= (row >> 1) | (row >> 2)
            if 14 <= dt <= 16:
                leg = ("copy", "write", "return")[dt - 14]
                pos = base + PATH[leg][1] - dt
                if flip == (k, leg):
                    row ^= 1 << pos
                    x ^= 1
                value = (row >> pos) & 1
                assert value == (x ^ (leg == "write"))
                observations.append(value)
                if dt == 16:
                    yield Sample(TICKS*k, SHIFT*k, raw & 1, *observations, coast)
                    if k == end:
                        return
        gate, y = instructions[k] if k < len(instructions) else (12, 0)
        x = gate >> (2*x + y) & 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", help="one external input bit per instruction")
    parser.add_argument("--gates", help="hex truth tables, default all NAND")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", nargs=2, metavar=("CLOCK", "LEG"),
                        help="invert one copy, write or return cell")
    args = parser.parse_args()
    flip = (int(args.flip[0]), args.flip[1]) if args.flip else None
    print(" tick   site  value  copy  write  return  right")
    for s in replay(program(args.data, args.gates), args.initial, extra=args.extra, flip=flip):
        print(f"{s.tick:5} {s.site:6} {s.value:6} {s.copy:5} {s.write:6} "
              f"{s.returned:7} {s.right:6}")


if __name__ == "__main__":
    main()
