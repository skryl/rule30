"""A generated NOR controls a recurring counter and a later XNOR bit."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.general.lamp_stop.borrow_toggle_field import LEAD, PAD, PERIOD, bits
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CYCLE = 16 * PERIOD
BASE = LEAD + (PAD << 192)


class Reading(NamedTuple):
    tick: int
    control: int
    data: int
    pair: int
    output: int


def east(z):
    """One tick of the 192-cell header and its repeating suffix."""
    v = z | (((z >> 192) & 3) << 212)
    return (v ^ ((v >> 1) | (v >> 2))) % (1 << 212)


def layout(x, y, data=0, west="000"):
    """Only sites 4, 5 and 0 depend on x, y and data, respectively."""
    if any(a not in (0, 1) for a in (x, y, data)):
        raise ValueError("expected binary operands")
    if len(west) < 3 or set(west) - {"0", "1"}:
        raise ValueError("supply at least three western bits")
    phase = BASE
    for _ in range(PERIOD-1):
        phase = east(phase)
    header = bits(phase, 212)
    if header[0] != "1" or east(phase) != BASE:
        raise RuntimeError("wrong starting phase")
    first = f"{int(data)}001{int(x)}{int(y)}001"
    return Row(west+first+header[:192], -len(west), "0", header[192:])


def observe(row, count, *, edits=(), backend="auto"):
    """Each optional (return index, moving offset) flip follows that reading."""
    if count < 0:
        raise ValueError("negative return count")
    ticks = [1+CYCLE*k for k in range(count+1)]
    flips = []
    for i, r in edits:
        if not 0 <= i < count or not -3 <= r <= 3:
            raise ValueError("expected an earlier return and an offset from -3 to 3")
        flips.append((ticks[i], ticks[i]+r))
    engine, words = sample(row, [(t, t-3, 12) for t in ticks], backend, flips=flips)
    return engine, [Reading(t, int(w[6]), int(w[3]), int(w[1:3], 2), int(w[0]))
                    for t, w in zip(ticks, words, strict=True)]


def sections():
    """Regenerate FieldRollCheck's 17 packed sections in ordinary Python."""
    drive = []
    e = BASE
    for _ in range(PERIOD):
        drive.append((e & 3) << 12)
        e = east(e)
    if e != BASE:
        raise RuntimeError("the header did not return")
    lanes = []
    for x, y, b, low, high in product(range(2), repeat=5):
        w = (2*high + 4*low + 8*b + 48 + 64*int(not (x or y)) +
             128*(x ^ y) + 256*y + 1536)
        for _ in range(16):
            lanes.append(w)
            for c in drive:
                z = w | c
                w = (z ^ ((z >> 1) | (z >> 2))) % 4096
    scale = sum(1 << (214+14*i) for i in range(512))
    mask = ((1 << 212)-1) + 4095*scale
    state = BASE + sum(w << (214+14*i) for i, w in enumerate(lanes))
    records = [state]
    for _ in range(128):
        for _ in range(96):
            z = state | (((state >> 192) & 3) << 212) | ((state & 3)*scale << 12)
            state = (z ^ ((z >> 1) | (z >> 2))) & mask
        records.append(state)
    return [sum(v << (7382*j) for j, v in enumerate(records[i:i+8]))
            for i in range(0, 129, 8)]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("x", type=int, choices=(0, 1))
    cli.add_argument("y", type=int, choices=(0, 1))
    cli.add_argument("--data", type=int, choices=(0, 1), default=0)
    cli.add_argument("--west", default="000")
    cli.add_argument("--updates", type=int, default=2)
    cli.add_argument("--flip", nargs=2, type=int, action="append", default=[],
                     metavar=("RETURN", "RAY"))
    cli.add_argument("--sections", action="store_true")
    args = cli.parse_args()
    name, readings = observe(layout(args.x, args.y, args.data, args.west),
                             args.updates, edits=args.flip)
    print(name)
    print("tick NOR data pair output")
    for reading in readings:
        print(*reading)
    if args.sections:
        for i, v in enumerate(sections()):
            print(f"  | {i} => {v:#x}")
