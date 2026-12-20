"""Self-feeding Boolean controller on fixed periodic exteriors."""
from __future__ import annotations

import argparse
from itertools import product

from research.bobbin.relay.bobbin_relay_shadow import (
    RECORDS, move, previous, source,
)
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

JOINT = 0x19066
MASKS = {"AND": 0x68, "NAND": 8, "OR": 0,
         "NOR": 0x30, "XOR": 0x1B, "XNOR": 3}
PREFIX = 0x24ADAA2AEACB1C79D39843DE94B5C59E
TAIL = 0x1246DD1983405FD
Command = tuple[str, int]
Block = list[Command]


def compile_prefix(program: list[Block]) -> tuple[int, int]:
    """A finite prefix of the infinite stock. No input bit enters this packing."""
    raw = 0
    width = 0
    for block in reversed(program):
        raw = JOINT | (move(raw, 1) << 17)
        width += 17
        for op, arg in reversed(block):
            raw = MASKS[op] | (arg << 2) | (raw << 8)
            width += 8
        raw &= (1 << width)-1
    return raw, width


def trace(a: int, b: int, program: list[Block], *, flip: int | None = None) -> str:
    """Equivalent scan calculation. -1 toggles the raw tick-four contact.

    A nonnegative flip toggles a block output. The finite-horizon theorem
    chooses the edited return large enough to include the last tested ray.
    """
    raw, width = compile_prefix(program)
    width += 30
    q = a & b
    x = move(source(a, b) | (raw << 30), 4)
    assert (x >> 4) & 1 == q
    if flip == -1:
        x ^= 16
        q ^= 1
    for _ in range(4):
        x, _ = previous(x, width)
    start = 30
    out = []
    for j, block in enumerate(program):
        for op, value in block:
            q = (RECORDS[op][2] >> (2*q + value)) & 1
        x, _ = previous(x, width)
        joint = start + 8*len(block)
        i = joint + 9
        assert (x >> i) & 1 == q
        out.append(str(q))
        if flip == j:
            x ^= 1 << i
            q ^= 1
        start = joint + 17
    return "".join(out)


def miniature(initial: int) -> Row:
    """The verified compact stock on a common 57-periodic left tail."""
    return Row(f"{PREFIX:0127b}{initial}", start=-127, left=f"{TAIL:057b}"[::-1])


def direct(initial: int, flip: int | None = None, *, long: bool = False,
           backend: str = "auto") -> tuple[str, str]:
    """Direct ordinary Rule 30 replay at shorter common returns.

    One diagnostic flip is applied after the indicated contact was seen.
    """
    count, period = (5, 524288) if long else (4, 32768)
    windows = []
    expected = []
    edit = None
    bit = initial
    for j in range(count):
        t = (j+1)*(period-1)
        i = 5+9*j
        windows.append((t, t-i, 1))
        bit ^= 1
        expected.append(str(bit))
        if flip == j:
            edit = (t, t-i)
            bit ^= 1
    name, values = sample(miniature(initial), windows, backend, flip=edit)
    assert values == expected, (initial, edit, values, expected)
    return name, "".join(values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true", help="five direct returns")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast for the direct replay")
    blocks = [[(op, bit)] for op, bit in zip(MASKS, (1, 1, 0, 0, 1, 0))]
    print("Six stages via the proved scan recurrence")
    print("untouched ", trace(1, 1, blocks))
    print("changed   ", trace(1, 1, blocks, flip=2))
    print("Direct compact controller, one change after the indicated output")
    count = 5 if args.long else 4
    for initial, flip in product(range(2), [None, *range(count-1)]):
        name, result = direct(initial, flip, long=args.long)
        which = "ordinary" if flip is None else f"flip {flip+1}  "
        print(f"input {initial}  {which}  {result}")
    print(f"Rule 30 backend {name}")


if __name__ == "__main__":
    main()
