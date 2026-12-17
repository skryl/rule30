"""One autonomous bit at every early and late Drum coordinate."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WEST = 0x29ff6e8dfd
HEAD = 0x3178e
EAST = 0x400807000


def field(n):
    """Cells from site -2 westward. The actual western field is infinite."""
    a, b = WEST, EAST
    tail = bytearray(HEAD >> i & 1 for i in reversed(range(18)))
    for i in range(n-18):
        tail.append(a & 1)
        a, b = (a | b) ^ (a >> 1) ^ (tail[i] << 38), a
    return tail


def install(bit, blocks, east=""):
    """Build the part of the seed needed for the finite replay."""
    if bit not in (0, 1) or blocks < 0 or set(east) - {"0", "1"}:
        raise ValueError("use a binary input and nonnegative block count")
    west = field(18+57*blocks)
    row = "".join(str(x) for x in west[::-1])+str(int(bit))+"1101"+east
    return Row(row, -1-len(west), "0", "0")


def wire(m, s, j, i, k, r):
    """One Drum source and destination. The same bit occupies every pin."""
    width = 254+41*m
    if m < 0 or s < 1 or j < 0 or not 0 <= i < 3+m or not 0 <= k < width or not 0 <= r < width:
        raise ValueError("invalid visit, child, or offset")
    return width*j+k, width*(s+(3+m)*j+i)+r


class Reading(NamedTuple):
    backend: str
    pins: str
    taps: str
    duals: str


def replay(bit, blocks, backend="auto", *, edits=(), east="", trace=False):
    """Diagnostic edits are (block, 0 or 8), applied after sampling that tick."""
    row = install(bit, blocks, east)
    edits = set(edits)
    if any(not 0 <= i < blocks or phase not in (0, 8) for i, phase in edits):
        raise ValueError("edits need an executed block and phase 0 or 8")
    flips = [(39*i+phase, -1-18*i) for i, phase in sorted(edits)]
    b = int(bit)
    checks = []
    pins, taps, duals = [], [], []
    for i in range(blocks+1):
        t, x = 39*i, -18*i
        checks.append((t, x-19, 23, HEAD+((0x16+b) << 18)))
        pins.append(str(b))
        if i == blocks:
            break
        b ^= int((i, 0) in edits)
        checks.append((t+7, x, 1, 1-b))
        checks.append((t+8, x-1, 1, b))
        if trace:
            checks.extend((t+k, x-20, 1, WEST >> k & 1) for k in range(39))
        taps.append(str(b))
        duals.append(str(1-b))
        b ^= int((i, 8) in edits)
    checks.sort()
    name, samples = sample(row, [q[:3] for q in checks], backend, flips=flips)
    for value, (t, x, w, expected) in zip(samples, checks):
        assert int(value[::-1], 2) == expected, (t, x, w, expected)
    return Reading(name, "".join(pins), "".join(taps), "".join(duals))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("blocks", type=int)
    parser.add_argument("--edit", nargs=2, type=int, action="append", default=[],
                        metavar=("BLOCK", "PHASE"))
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    print(replay(args.bit, args.blocks, edits=map(tuple, args.edit), trace=args.trace))
