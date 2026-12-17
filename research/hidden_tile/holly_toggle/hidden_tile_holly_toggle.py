"""Replay a three-slot Rule 30 FIFO with any eight-entry admission table."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import search

from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN, commands, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_hub.hidden_tile_holly_hub import Result
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PIN = 1184
ADMIT = 66987
XOR = 0x3C
ROTATE = 0xF0
IN = ((4, 5), (6, 3), (0, 1), (7, 2))
OUT = ((6, 4), (1, 7), (5, 0), (3, 2))
GATE = (SPIN,)*10 + (338699, 280555) + (SPIN,)*6


@lru_cache(maxsize=2)
def permutation(name):
    source = (REPO_ROOT/"Rule30"/"HiddenTileHollyToggleKeys.lean").read_text()
    v = int(search(r"def "+name+r" := decode 189 (0x[0-9a-f]+)", source)[1], 16)
    out = []
    while v > 1:
        v, d = divmod(v, 3)
        out.extend(COMMANDS[d])
    if v != 1 or len(out) != 189:
        raise ValueError("invalid permutation witness")
    return tuple(out)


def switches(mask):
    if not isinstance(mask, int) or not 0 <= mask <= 255:
        raise ValueError("the admission table must be an eight-bit integer")
    for q, pair in enumerate(IN):
        lo, hi = (mask >> j & 1 for j in (q, q+4))
        yield pair[not (lo or hi)], pair[lo], lo == hi


def compile_turn(mask):
    middle = tuple(q for key in switches(mask) for q in commands(*key))
    return LAND + permutation("before") + middle + GATE + permutation("afterGate")


@lru_cache(maxsize=12)
def tape(program, backend):
    if not program:
        return ""
    target = load(compile_turn(program[0]), tape(program[1:], backend), backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    assert len(y) == PERIOD*len(program)
    return y


def replay(bits, program, *, flip=None, backend="auto", right="0", scan=False):
    """Entry j of each table is bit j, with j the three logical FIFO bits.

    The optional diagnostic flips one cell after the admission sample.
    """
    program = tuple(program)
    if len(bits) != 3 or set(bits) - {"0", "1"}:
        raise ValueError("expected three logical bits, head first")
    if not program or (flip is not None and flip not in range(len(program))):
        raise ValueError("expected at least one table and an in-range edit")
    y = tape(program, backend)
    row = Row(y+packet(int(bits, 2) ^ 4), -len(y), right=right)
    edit = None if flip is None else (flip*PERIOD+ADMIT, PIN)
    points = []
    for k in range(len(program)):
        base = k*PERIOD
        points.extend([(base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1), (base+ADMIT-141, 1242, 11),
                       (base+ADMIT, PIN, 1), (base+ADMIT+93, 1134, 11)])
    points.append((len(program)*PERIOD, 0, 11))
    if scan:
        points.extend((t, SENSOR, 1) for t in range(len(program)*PERIOD)
                      if t % PERIOD != MARK)
        points.sort(key=lambda point: point[0])
    actual, data = sample(row, points, backend, flip=edit)
    starts = None
    if scan:
        column = "".join(v for (_, x, _), v in zip(points, data) if x == SENSOR)
        if len(column) != PERIOD*len(program):
            raise AssertionError("incomplete column")
        starts = tuple(positions(column, VERTICAL))
        data = [v for (t, x, _), v in zip(points, data) if x != SENSOR or t % PERIOD == MARK]
    packets, pins, expected = [], [], []
    for k in range(len(program)+1):
        physical = data[6*k]
        packets.append(str(1-int(physical[4]))+physical[6:8])
        if packets[-1] != bits or not physical.startswith(packet(int(bits, 2) ^ 4)):
            raise AssertionError(("packet", k, bits, physical))
        if k == len(program):
            break
        panel, clock_bit, incoming, fresh, outgoing = data[6*k+1:6*k+6]
        if int(clock_bit) != (bits != "000") or (panel == SPATIAL) != (bits == "000"):
            raise AssertionError(("clock", k))
        if bits == "000":
            expected.append(k*PERIOD+ANCHOR)
        q = int(bits[1:], 2)
        b = program[k] >> int(bits, 2) & 1
        if not incoming.startswith(packet(IN[q][b])) or int(fresh) != b:
            raise AssertionError(("contact", k, incoming, fresh))
        pins.append(int(fresh))
        v = int(fresh) ^ (k == flip)
        if not outgoing.startswith(packet(OUT[q][v])):
            raise AssertionError(("recovery", k, outgoing))
        bits = bits[1:]+str(v)
    if scan and starts != tuple(expected):
        raise AssertionError(("vertical pattern", starts, expected))
    return Result(actual, tuple(packets), tuple(pins), starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="three logical FIFO bits, head first")
    parser.add_argument("tables", nargs="+", type=lambda n: int(n, 0),
                        help="one mask per turn, e.g. 0x3c for head XOR second")
    parser.add_argument("--flip", type=int, help="invert this zero-based admission after reading")
    parser.add_argument("--scan", action="store_true", help="also check every sensor window")
    args = parser.parse_args()
    try:
        r = replay(args.bits, args.tables, flip=args.flip, scan=args.scan)
    except ValueError as e:
        parser.error(str(e))
    print(f"{r.backend}, {PERIOD*len(r.pins)} ticks")
    print("turn    tick  slots  mask  pin  stored  next")
    for k, b in enumerate(r.pins):
        print(f"{k:4d} {k*PERIOD:7d}    {r.packets[k]}  {args.tables[k]:#04x}"
              f"    {b}       {b ^ (k == args.flip)}   {r.packets[k+1]}")
    if r.starts is not None:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
