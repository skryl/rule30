"""Direct Rule 30 replay of the loaded array and the advancing two-cell gates.

Every listed sample is from the linear-size seed. The short schedule
takes 36 turns. The proof uses a slower schedule for joint retention.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.recurrent.recurrent import DOCK, LEFT, _evolve
from research.general.rule30.rule30 import Row, binary


WORD = 0x2356A4A6B0966E3AC7D746DAE6
BASE = Row(DOCK + f"{WORD:0102b}"[::-1], -272, LEFT)
EDITS = ("x", "y", "copy-x", "copy-y", "gate")


def _read(z, j, length):
    return "".join(str(z >> (j+k) & 1) for k in range(length))


@lru_cache(maxsize=2)
def _background():
    # Store the right-moving row at tick three, with a whole period on the left.
    lo = -512-12238
    z = int("".join(str(BASE[i]) for i in range(517, lo-1, -1)), 2)
    bits = _read(_evolve(z, 3), 0, 12238+1024)
    return bits[12238:], bits[:12238][::-1]


def _pair(bits):
    if len(binary(bits)) != 2:
        raise ValueError("use a two-bit pair")
    tape, _ = _background()
    return tape[:512+69] + bits + tape[512+71:]


def seed(pair, triples=()):
    """Raw XY at 69,70 then XYZ at 69,70,16 in each 128-cell block."""
    data = [_pair(pair)]
    for item in triples:
        if len(binary(item)) != 3:
            raise ValueError("use one three-bit XYZ word per stored entry")
        z = _pair(item[:2])[512:640]
        data.append(z[:16] + item[2] + z[17:])
    return Row("".join(data), -512, _background()[1])


def _window(row, lo, hi):
    return int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)


def parallel(row, count):
    """Read the independent old triples at the start and the delayed targets."""
    if count < 0:
        raise ValueError("negative count")
    if not count:
        return
    z = _window(row, 512, 511+128*count)
    after = _evolve(z, 37)
    for i in range(count):
        j = 128*i
        yield (_read(z, j+69, 2) + _read(z, j+16, 1), after >> (j+16) & 1)


@dataclass(frozen=True)
class Contact:
    index: int
    tick: int
    site: int
    first: str
    arms: str
    copy: str
    gate_tick: int
    gate_site: int
    gate: int
    report: int


def replay(row, count, edit=None):
    """Read active gates on one cone, with an optional single-cell test."""
    if count < 1:
        raise ValueError("positive contact count required")
    if edit is not None and (not 0 <= edit[0] < count or edit[1] not in EDITS):
        raise ValueError("unknown contact or site")
    lo, hi = -684*count, 128+252*count
    z = _window(row, lo, hi)
    for i in range(count):
        j = -684*i-lo
        for k, name in enumerate(("x", "y")):
            if edit == (i, name):
                z ^= 1 << (j+69+k)
        first = _read(z, j+69, 2)
        z = _evolve(z, 3)
        arms = _read(z, j+63, 4)
        z = _evolve(z, 1)
        for k, name in enumerate(("copy-x", "copy-y")):
            if edit == (i, name):
                z ^= 1 << (j+63+k)
        copy = _read(z, j+63, 2)
        z = _evolve(z, 17)
        if edit == (i, "gate"):
            z ^= 1 << (j+38)
        gate = z >> (j+38) & 1
        delta, ray = (20, 11) if i % 2 else (16, 16)
        z = _evolve(z, delta)
        report = z >> (j+ray) & 1
        yield Contact(i, 468*i, 69-216*i, first, arms, copy, 468*i+21,
                      59-216*i, gate, report)
        z = _evolve(z, 468-21-delta)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pair", help="initial XY")
    parser.add_argument("triples", nargs="*", help="independent old entries XYZ")
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--edit", nargs=2, metavar=("INDEX", "SITE"),
                        help="x, y, copy-x, copy-y or gate")
    args = parser.parse_args()
    row = seed(args.pair, args.triples)
    flip = None if args.edit is None else (int(args.edit[0]), args.edit[1])
    for i, (bits, result) in enumerate(parallel(row, len(args.triples))):
        print(f"Old triple {i}  {bits}   target at tick 37  {result}")
    print(" i  tick   site   XY  arms  copy  gate tick  gate site   bit  report")
    for r in replay(row, args.count, flip):
        print(f"{r.index:2} {r.tick:5} {r.site:6}   {r.first}  {r.arms}    {r.copy}"
              f"  {r.gate_tick:9}  {r.gate_site:9}     {r.gate}       {r.report}")
