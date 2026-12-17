"""A fixed three-slot FIFO. Every generated item arrives at site 3372."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import search

from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PIN = 3372
ADMIT = 62231


@lru_cache(maxsize=3)
def keys(name):
    text = (REPO_ROOT/"Rule30"/"HiddenTileHollyHubKeys.lean").read_text()
    code = search(r'def '+name+r' := keys "([012]+)"', text)[1]
    return tuple(op for d in code for op in COMMANDS[int(d)])


def commands(carry, mask):
    a = keys("wet" if carry else "dry")
    b = keys("afterGate")
    assert len(a) == 229 and len(b) == 552
    return LAND+a+(503059-mask,)+(SPIN,)*10+b


@lru_cache(maxsize=12)
def tape(program, backend):
    if not program:
        return ""
    carry, mask = program[0]
    target = load(commands(carry, mask), tape(program[1:], backend), backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    assert len(y) == PERIOD*len(program)
    return y


def board(bits, program, backend="auto", right="0"):
    program = tuple(map(tuple, program))
    if len(bits) != 3 or set(bits)-{"0", "1"}:
        raise ValueError("use three initial bits")
    if not program or any(c not in (0, 1) or d not in (0, 1) for c, d in program):
        raise ValueError("use a nonempty list of binary carry and mask pairs")
    y = tape(program, backend)
    return Row(y+packet(int(bits, 2) ^ 4), -len(y), right=right)


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    pins: tuple
    starts: tuple | None


def replay(bits, program, *, flip=None, backend="auto", right="0", scan=False):
    """Read one trajectory. Optional flip follows the selected pin sample.

    starts is None unless the entire sensor column was scanned.
    """
    program = tuple(map(tuple, program))
    if flip is not None and flip not in range(len(program)):
        raise ValueError("flip must select an admission")
    row = board(bits, program, backend, right)
    edit = None if flip is None else (flip*PERIOD+ADMIT, PIN)
    points = []
    for k in range(len(program)):
        base = k*PERIOD
        points.extend([(base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1), (base+ADMIT-13, PIN-13, 19),
                       (base+ADMIT, PIN, 1)])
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
        physical = data[5*k]
        packets.append(str(1-int(physical[4]))+physical[6:8])
        if packets[-1] != bits or not physical.startswith(packet(int(bits, 2) ^ 4)):
            raise AssertionError(("packet", k, bits, physical))
        if k == len(program):
            break
        carry, mask = program[k]
        panel, clock_bit, control, fresh = data[5*k+1:5*k+5]
        if int(clock_bit) != (bits != "000") or (panel == SPATIAL) != (bits == "000"):
            raise AssertionError(("clock", k))
        if bits == "000":
            expected.append(k*PERIOD+ANCHOR)
        if control != word(503059-mask, 19):
            raise AssertionError(("command", k))
        if int(fresh) != (mask ^ (carry and bits == "100")):
            raise AssertionError(("pin", k, fresh))
        pins.append(int(fresh))
        bits = bits[1:]+str(int(fresh) ^ int(k == flip))
    if scan and starts != tuple(expected):
        raise AssertionError(("vertical pattern", starts, expected))
    return Result(actual, tuple(packets), tuple(pins), starts)


OPS = {"0": (0, 0), "1": (0, 1), "c": (1, 0), "x": (1, 1)}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="three logical bits, head first")
    parser.add_argument("--program", default="c0cc0c",
                        help="one character per turn, 0/1 constant, c conditional, x inverted")
    parser.add_argument("--flip", type=int, help="invert this zero-based pin after reading")
    parser.add_argument("--scan", action="store_true", help="check every sensor window")
    args = parser.parse_args()
    if set(args.program)-OPS.keys():
        parser.error("expected only 0, 1, c or x in the program")
    try:
        r = replay(args.bits, [OPS[c] for c in args.program], flip=args.flip, scan=args.scan)
    except ValueError as error:
        parser.error(str(error))
    print(f"{r.backend}, {len(r.pins)*PERIOD} ticks")
    print("turn    tick   slots  op   pin   stored  next")
    for k, (op, raw) in enumerate(zip(args.program, r.pins)):
        print(f"{k:4d} {k*PERIOD:7d}     {r.packets[k]}   {op}     {raw}"
              f"        {raw ^ (k == args.flip)}   {r.packets[k+1]}")
    if r.starts is not None:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
