"""Two writes per pair with a computed first selector and a fresh second selector.

Use the short spacing. The simultaneous tape theorem has vastly larger
waits. Every sample here comes from ordinary Rule 30 on a full cone.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.recurrent.recurrent import LEFT, _evolve
from research.general.recurrent_program.recurrent_program import BASE, CLOCK, _ground, _prepend
from research.general.rule30.rule30 import Row, binary


COMMANDS = (
    (436991, 503610, 4), (336633, 301710, 2),
    (455610, 172341, 2), (352513, 407366, 6),
    (438213, 349963, 5), (337730, 100024, 7),
    (456608, 454840, 1), (353537, 285901, 0),
)
ADJUST = (469954, 263869, 89655, 137379, 372854, 100247, 231798, 192385)
EDITS = ("selector", "low", "high", "last")


@lru_cache(maxsize=16)
def _compile(program):
    tape = ""
    for item in reversed(program):
        if len(binary(item)) != 3:
            raise ValueError("each instruction needs two data bits and a selector")
        q, r, phase = COMMANDS[int(item, 2)]
        for op in (CLOCK,) * 47 + (ADJUST[phase],) + (CLOCK,) * 46 + (r, q):
            tape = _prepend(op, tape)
    for _ in range(32):
        tape = _prepend(CLOCK, tape)
    size = 272 + max(0, (len(tape)-272+12237)//12238)*12238
    return (tape + _ground(size)[len(tape):])[::-1]


def seed(program, a, b):
    """Only two positive sites depend on the initial NAND inputs."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("the two inputs must be bits")
    tape = _compile(tuple(program))
    data = BASE | (a << 21) | (b << 32)
    return Row(tape + f"{data:0256b}"[::-1], -len(tape), LEFT)


@dataclass(frozen=True)
class Pair:
    i: int
    tick: int
    low_site: int
    loaded: tuple[int, int, int]
    gate: int
    first: tuple[int, int]
    arms: tuple[int, int, int, int]
    second: tuple[int, int]
    receiver: int


def replay(row, count, edit=None):
    """An optional (index, site) edits one bit in the entire calculation."""
    if count < 1:
        raise ValueError("need a positive number of pairs")
    if edit is not None and (not 0 <= edit[0] < count or edit[1] not in EDITS):
        raise ValueError("invalid comparison location")
    last = 32 + 96*count
    lo, hi = -19*last, 7*last+76
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    z = _evolve(z, 416)
    for i in range(count):
        n = 32+96*i
        j = -19*n-lo
        loaded = tuple((z >> (j-k)) & 1 for k in (9, 5, 3))
        z = _evolve(z, 4)
        if edit == (i, "selector"):
            z ^= 1 << (j+68)
        gate = z >> (j+68) & 1
        z = _evolve(z, 54)
        for name, k in (("low", 9), ("high", 5)):
            if edit == (i, name):
                z ^= 1 << (j-k)
        first = (z >> (j-9) & 1, z >> (j-5) & 1)
        arms = tuple((z >> (j-k)) & 1 for k in (8, 7, 4, 3))
        z = _evolve(z, 1)
        if edit == (i, "last"):
            z ^= 1 << (j-9)
        second = (z >> (j-9) & 1, z >> (j-5) & 1)
        z = _evolve(z, 1248-59)
        received = _evolve(z, 4) >> (j-19*96+68) & 1
        yield Pair(i, 13*n, -6*n-9, loaded, gate, first, arms, second, received)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="the two raw NAND inputs")
    parser.add_argument("program", nargs="+", help="triples ABC in issue order")
    parser.add_argument("--edit", nargs=2, metavar=("INDEX", "SITE"),
                        help="change one selector, low, high or last cell")
    args = parser.parse_args()
    if len(binary(args.bits)) != 2:
        parser.error("expected two bits")
    flip = None if args.edit is None else (int(args.edit[0]), args.edit[1])
    source = seed(args.program, *map(int, args.bits))
    print(" i   tick   site   ABC   gate   first   second   next")
    for pair in replay(source, len(args.program), flip):
        print(f"{pair.i:2} {pair.tick:6} {pair.low_site:6}   "
              f"{''.join(map(str, pair.loaded))}     {pair.gate}      "
              f"{''.join(map(str, pair.first))}       "
              f"{''.join(map(str, pair.second))}      {pair.receiver}")
