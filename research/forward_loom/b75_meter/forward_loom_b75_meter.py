"""Replay a resettable mod-7 clock with a single active-low intervention pin."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import SPIN, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (
    FACE, LAND, OPS, SEND, clock, expand, packet, turn,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PHASE = (5, 7, 4, 3, 1, 0, 6)
MIDDLE = (1,)*30 + (5, 4, 1)
UNIT = 524288
PIN = -3


def _custom(pre, post, depth, future, backend):
    distance = 592+9*depth
    date = 511+10*depth
    y = load(LAND+post, future, backend)
    y = preload(y, 449, clock(), backend)
    rim = tuple(stock(13+11*t-distance-2)+2*stock(13+11*t-distance-1)
                for t in range(101))
    y = preload(y+word(FACE, 585)[:583], date, rim, backend)
    plate = "".join(str(stock(13+i)) for i in range(-distance-2, -24))
    y = preload(y+plate+word(0xbbab41, 24), 640, (0,), backend)
    return load(pre+SEND, y+"0"*1280, backend)


@lru_cache(maxsize=4)
def tape(count, backend="auto"):
    """Compile count returns. The western tape is independent of all pulses."""
    if not isinstance(count, int) or count < 1:
        raise ValueError("expected a positive number of intervals")
    y = ""
    for _ in range(count):
        y = _custom(expand(OPS[5][0]), (SPIN,)*1291, 8777, y, backend)
        for k in reversed(MIDDLE):
            y = turn(k, y, backend)
        y = _custom((120629,)+(SPIN,)*4, (), 1031, y, backend)
    if len(y) != count*UNIT or not y.endswith("100"):
        raise AssertionError("wrong meter size or pin layout")
    return y


def replay(events="0", *, start=0, backend="auto", right="0"):
    """Every '1' forces a single high pin low at the corresponding date."""
    if not events or set(events)-{"0", "1"}:
        raise ValueError("use a nonempty string of 0s and 1s")
    if start not in range(7):
        raise ValueError("start must be a residue between zero and six")
    y = tape(len(events), backend)
    row = Row(y+packet(PHASE[start]), -len(y), right=right)
    points, edits, expected = [], [], []
    slot = start
    for k, pulse in enumerate(events):
        t = k*UNIT
        points.extend([(t, PIN, 14), (t+1, -2, 2)])
        if pulse == "1":
            edits.append((t, PIN))
        expected.append(packet(PHASE[slot]))
        slot = 1 if pulse == "1" else (slot+1) % 7
    points.append((UNIT*len(events), 0, 11))
    actual, values = sample(row, points, backend, flips=edits)
    out = []
    for k, (pulse, phase) in enumerate(zip(events, expected)):
        raw, pair = values[2*k:2*k+2]
        if not raw.startswith("100"+phase):
            raise AssertionError((k, raw, phase))
        if pair != ("0" if pulse == "1" else "1")+raw[3]:
            raise AssertionError((k, raw, pair))
        if (pair == "00") != (pulse == "1" and raw[9] == "1"):
            raise AssertionError((k, raw, pair))
        out.append((k*UNIT, int(raw[9]), int(pulse), pair))
    if not values[-1].startswith(packet(PHASE[slot])):
        raise AssertionError((values[-1], slot))
    return actual, out, slot


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("events", nargs="?", default="0",
                        help="0 for no intervention, 1 to clear site -3 at that date")
    parser.add_argument("--start", type=int, default=0)
    args = parser.parse_args()
    name, samples, final = replay(args.events, start=args.start)
    print("tick      x6   edit  next-pair")
    for t, high, edit, pair in samples:
        print(f"{t:8d}  {high}    {edit}     {pair}")
    print(f"{name}, next slot {final}")
