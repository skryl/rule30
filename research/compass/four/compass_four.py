"""Compile and replay the 32,768 reversible tables on raw rays 5,4,1,0."""
from research import REPO_ROOT
import argparse
from pathlib import Path
import re

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


TICKS = 512
WIDTH = 54
KEYS = 1 << 15
RAYS = (5, 4, 1, 0)
COUNTER = 0x4111
SOURCE = REPO_ROOT.joinpath("Rule30") / "CompassFourTable.lean"
COLUMNS = tuple(int(v, 16) for v in re.findall(r"^  0x([0-9a-f]+)", SOURCE.read_text(), re.M))
if len(COLUMNS) != WIDTH - 6 or any(v.bit_length() > KEYS for v in COLUMNS):
    raise ValueError("malformed program dictionary")


def slots(value):
    """Index of each toggle in key order. Values are binary dbac, d first."""
    d, b, a = value >> 3, value >> 2 & 1, value >> 1 & 1
    return 14, 7*d, 7*d + 1 + b, 7*d + 3 + b + 2*a


def step(key, value):
    if not 0 <= key < KEYS or not 0 <= value < 16:
        raise ValueError("expected a 15-bit key and a four-bit state")
    i, j, k, l = slots(value)
    return value ^ ((key >> i & 1) << 3 | (key >> j & 1) << 2 |
                    (key >> k & 1) << 1 | (key >> l & 1))


def compile_table(table):
    """Return the unique key or reject a table outside the physical family."""
    if len(table) != 16 or any(not 0 <= value < 16 for value in table):
        raise ValueError("supply sixteen four-bit images")
    entries = {}
    for x, y in enumerate(table):
        for i, mask in zip(slots(x), (8, 4, 2, 1)):
            bit = int(bool((x ^ y) & mask))
            if entries.setdefault(i, bit) != bit:
                raise ValueError("a toggle depends on its target or a later input")
    return sum(v << i for i, v in entries.items())


def state(key, value):
    """Initial cells in increasing site order. All other sites are blank."""
    if not 0 <= key < KEYS or not 0 <= value < 16:
        raise ValueError("expected a 15-bit key and a four-bit state")
    data = list("001000")
    for ray, bit in zip(RAYS, f"{value:04b}"):
        data[ray] = bit
    return "".join(data) + "".join(str(col >> key & 1) for col in COLUMNS)


def run(key, value, count=16, backend="auto"):
    """Windows on the same Rule 30 orbit, including both spacers and code."""
    if count < 0:
        raise ValueError("round count must be nonnegative")
    windows = [(i*TICKS, i*TICKS, WIDTH) for i in range(count + 1)]
    _, raw = sample(Row(state(key, value)), windows, backend)
    for i, cells in enumerate(raw):
        if cells != state(key, value):
            raise AssertionError((key, i, value, cells))
        yield i*TICKS, value, cells
        value = step(key, value)


def check_all():
    """One independent lane per key, one Python integer per physical site."""
    mask = (1 << KEYS) - 1
    # Bit k of stripe[j] is the j-th bit of k.
    stripe = [mask // (1 + (1 << (1 << j))) << (1 << j) for j in range(15)]
    for x in range(16):
        row = [0, 0, mask, 0, 0, 0, *COLUMNS, 0, 0]
        for ray, bit in zip(RAYS, f"{x:04b}"):
            row[ray] = mask if bit == "1" else 0
        want = row.copy()
        for ray, slot in zip(RAYS, slots(x)):
            want[ray] ^= stripe[slot]
        # At time t, list index i denotes site t+i. Sites t+54 and
        # farther right are zero by induction from the blank exterior.
        for _ in range(TICKS):
            row = [left ^ (center | right)
                   for left, center, right in zip(row, row[1:], row[2:])] + [0, 0]
        if row != want:
            raise AssertionError(f"replay failed for input {x:04b}")
    return 16 * KEYS


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("key", nargs="?", type=lambda s: int(s, 16), default=COUNTER)
    parser.add_argument("state", nargs="?", type=lambda s: int(s, 2), default=8)
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    if args.check:
        print(f"Replayed {check_all():,} program and input pairs.")
    else:
        print("    tick  dbac  raw cells in site order")
        for tick, value, cells in run(args.key, args.state, args.rounds, args.backend):
            print(f"{tick:8d}  {value:04b}  {cells}")
