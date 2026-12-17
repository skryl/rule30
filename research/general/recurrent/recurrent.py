"""Replay the autonomous three-bit nonlinear feedback circuit on Rule 30."""
import argparse
from dataclasses import dataclass

from research.general.rule30.rule30 import Row


def _evolve(x, ticks):
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def _background():
    """Grow the 19-bit command leftwards by undoing a 13-tick turn."""
    x = 280326
    tape = f"{x:019b}"
    for i in range(279 + 12238):
        if i == 279:
            begin = x
        bit = (_evolve(x << 1, 13) ^ (x >> 18)) & 1
        x = ((x << 1) | bit) & ((1 << 26) - 1)
        tape += str(bit)
    if x != begin:
        raise AssertionError("left control tape failed to close")
    return tape[:272][::-1], tape[272:272+12238]


DOCK, LEFT = _background()
BASE = 0x33da72c8a39e102544bd5b53853a510951756a876879fa3980c33520b1cf16a6
TAPS = (8, 6, 21)


def start(a, b, c):
    """Three raw addresses, a fixed left period and the blank right side."""
    if not all(i in (0, 1) for i in (a, b, c)):
        raise ValueError("inputs must be bits")
    word = BASE | (a << 8) | (b << 6) | (c << 21)
    return Row(DOCK + f"{word:0256b}"[::-1], -272, LEFT)


@dataclass(frozen=True)
class Visit:
    k: int
    tick: int
    site: int
    inputs: tuple[int, int, int]
    gate: int
    register: tuple[int, int, int]
    stored: int
    packet: int


def replay(row, visits, edit=None, operand=False):
    """Direct evolution in one finite light cone, beginning at tick zero.

    The optional comparison copy changes one cell, at the specified
    visit only. By default this cell is the gate output. With operand
    set it is the third gate input, one tick earlier.
    """
    if visits < 1 or (edit is not None and not 0 <= edit < visits):
        raise ValueError("need a positive count and an edit within the run")
    last = 40 + visits - 1
    lo, hi = -19 * last, 101 + 7 * last
    x = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    x = _evolve(x, 13 * 40)
    for k in range(visits):
        n = 40+k
        j = -19*n-lo
        packet = (x >> j) & ((1 << 102)-1)
        x = _evolve(x, 3)
        if k == edit and operand:
            x ^= 1 << (j+70)
        q = tuple((x >> (j+i)) & 1 for i in (68, 69, 70))
        a = (x >> (j+58)) & 1
        b = (x >> (j+64)) & 1
        d = 1-q[0] if b else q[2]
        x = _evolve(x, 1)
        if k == edit and not operand:
            x ^= 1 << (j+68)
        gate = (x >> (j+68)) & 1
        x = _evolve(x, 2)
        stored = (x >> (j+67)) & 1
        yield Visit(k, 523+13*k, -169-6*k, q, gate, (a, b, d), stored, packet)
        x = _evolve(x, 7)


def _bits(q):
    return "".join(map(str, q))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="three initial bits at sites 8, 6 and 21")
    parser.add_argument("--visits", type=int, default=16)
    parser.add_argument("--edit", type=int, help="one diagnostic edit at visit k")
    parser.add_argument("--operand", action="store_true", help="edit C instead of the output")
    args = parser.parse_args()
    if len(args.bits) != 3 or set(args.bits) - {"0", "1"}:
        parser.error("expected three binary digits")
    row = start(*map(int, args.bits))
    print(" k    tick    site   ABC   gate   abd   copy")
    for v in replay(row, args.visits, args.edit, args.operand):
        print(f"{v.k:2} {v.tick:7} {v.site:7}   {_bits(v.inputs)}     {v.gate}    "
              f"{_bits(v.register)}     {v.stored}")
