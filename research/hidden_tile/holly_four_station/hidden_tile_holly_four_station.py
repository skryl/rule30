"""Replay stationary four-slot head feedback, including a one-cell diagnostic."""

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
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_four_ring.hidden_tile_holly_four_ring import CODE, STEP, advance, commands
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PIN = 2571
ADMIT = 64012
NIBBLES = (4, 2, 8, 9, 0, 12, 1, 10)
INBOUND = (SPIN,)*18 + (16679,) + (STEP,)*16 + (154911,) + (STEP,)*31
OUTBOUND = (STEP,)*2 + (334865,) + (STEP,)*18 + (8514,) + (SPIN,)*6


@lru_cache(maxsize=3)
def permutation(name):
    filename = "HiddenTileHollyFourStation" + ("In" if name == "beforeGate" else "Out")
    source = (REPO_ROOT/"Rule30"/(filename+".lean")).read_text()
    n = {"beforeGate": 300, "afterN": 289, "afterC": 297}[name]
    v = int(search(rf"def {name} := decode {n} (0x[0-9a-f]+)", source)[1], 16)
    out = []
    while v > 1:
        v, d = divmod(v, 3)
        out.extend(COMMANDS[d])
    if v != 1 or len(out) != n:
        raise ValueError("invalid permutation witness")
    return tuple(out)



def compile_turn(op):
    if op not in ("N", "C"):
        raise ValueError("expected N or C")
    return (LAND + permutation("beforeGate") + INBOUND + commands(op)
            + OUTBOUND + permutation("after"+op))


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


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    starts: tuple | None
    column: str | None


def replay(bits, program, *, flip=None, backend="auto", right="0", scan=False):
    """Replay a finite cone. An optional diagnostic changes one cell after sampling."""
    if len(bits) != 4 or set(bits) - set("01") or int(bits, 2) not in NIBBLES:
        raise ValueError("choose one of " + ", ".join(f"{v:04b}" for v in NIBBLES))
    if not program or set(program) - set("NC"):
        raise ValueError("choose a nonempty sequence of N and C")
    if flip is not None and flip not in range(len(program)):
        raise ValueError("flip must select a turn")
    y = tape(program, backend)
    row = Row(y+packet(NIBBLES.index(int(bits, 2))), -len(y), right=right)
    edit = None if flip is None else (flip*PERIOD+ADMIT, PIN)
    points = []
    for k, op in enumerate(program):
        base = k*PERIOD
        steps = len(commands(op))
        points.extend([(base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1), (base+ADMIT, 2550, 30),
                       (base+64023, 2556, 1), (base+64043, 2560, 1), (base+64049, 2547, 1),
                       (base+ADMIT+13*steps, 2550-6*steps, 30)])
    points.append((len(program)*PERIOD, 0, 11))
    if scan:
        points.extend((t, SENSOR, 1) for t in range(len(program)*PERIOD)
                      if t % PERIOD != MARK)
        points.sort(key=lambda point: point[0])
    actual, data = sample(row, points, backend, flip=edit)
    starts = column = None
    if scan:
        column = "".join(v for (_, x, _), v in zip(points, data) if x == SENSOR)
        if len(column) != PERIOD*len(program):
            raise AssertionError("incomplete column")
        starts = tuple(positions(column, VERTICAL))
        data = [v for (t, x, _), v in zip(points, data) if x != SENSOR or t % PERIOD == MARK]
    shells, _ = words()
    packets, expected = [], []
    for k in range(len(program)+1):
        physical = data[8*k]
        i = NIBBLES.index(int(bits, 2))
        if not physical.startswith(packet(i)):
            raise AssertionError(("packet", k, bits, physical))
        packets.append(bits)
        if k == len(program):
            break
        panel, pulse, raw, third, head, second, written = data[8*k+1:8*k+8]
        if int(pulse) != (bits != "0000") or (panel == SPATIAL) != (bits == "0000"):
            raise AssertionError(("alarm", k))
        if bits == "0000":
            expected.append(k*PERIOD+ANCHOR)
        if not raw.startswith(shells[CODE[int(bits, 2)]]):
            raise AssertionError(("entry", k, bits, raw))
        if k != flip:
            observed = head+str(1-int(second))+third+str(1-int(raw[16]))
            if observed != bits:
                raise AssertionError(("slots", k, bits, observed))
        if bits[1:] == "100" and raw[21] != bits[0]:
            raise AssertionError(("contact", k, bits, raw[21]))
        if k == flip and bits == "0100":
            bits = "1100"
        bits = advance(bits, program[k])
        if not written.startswith(shells[CODE[int(bits, 2)]]) or written[16] == bits[-1]:
            raise AssertionError(("admission", k, bits, written))
    if scan and starts != tuple(expected):
        raise AssertionError(("vertical pattern", starts, expected))
    return Result(actual, tuple(packets), starts, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="allowed four-slot word, oldest first")
    parser.add_argument("program", help="N negates and C copies the head in context 100")
    parser.add_argument("--flip", type=int, help="change one physical bit during this turn")
    parser.add_argument("--scan", action="store_true", help="also check every sensor window")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
    except ValueError as e:
        parser.error(str(e))
    print(result.backend, "oldest first")
    print("turn    tick  slots  op  pulse")
    for k, bits in enumerate(result.packets):
        op = args.program[k] if k < len(args.program) else ""
        note = "  edited after sampling" if k == args.flip else ""
        pulse = str(int(bits != "0000")) if op else ""
        print(f"{k:4d} {k*PERIOD:7d}   {bits}   {op}    {pulse}{note}".rstrip())
    if result.starts is not None:
        print("alarm starts", result.starts)


if __name__ == "__main__":
    main()
