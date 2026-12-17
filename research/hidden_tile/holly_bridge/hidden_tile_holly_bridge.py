"""Read d00 blocks while preserving two earlier cyclic tag appends."""

from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, PERIOD, SPIN, load, turn, word
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, command, positions, take
from research.hidden_tile.holly_switch.hidden_tile_holly_switch import DELAY, ENCODE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

RULES = ("01", "1", "")
BOOT = (0, 2, 1, 3, 0, 0, 3, 0)
KEEP = (1, 3, 0, 2, 0, 0, 0, 0)
USE = (4, 6, 0, 7, 0, 0, 0, 0)
SCRUB = (0, 1, 2, 3)*2
HOLD = tuple(tuple(f[i] for i in ARRIVE) for f in (
    (1, 4, 6, 7, 0, 0, 2, 3), (5, 0, 0, 0, 0, 0, 2, 3),
))
CROSS = 64389


def seed(pair, blocks):
    if len(binary(pair)) != 2:
        raise ValueError("expected a two-bit input")
    return pair + "".join(d+"00" for d in binary(blocks))


def commands(blocks, turns):
    if turns < 1:
        raise ValueError("expected at least one turn")
    fs = [BOOT, KEEP if binary(blocks) else USE]
    for j, d in enumerate(blocks, 1):
        fs.extend((HOLD[int(d)], SCRUB, KEEP if j < len(blocks) else USE))
    while len(fs) < turns:
        fs.append(command(RULES[len(fs) % 3]))
    return tuple(fs[:turns])


@lru_cache(maxsize=1)
def prefix(blocks, turns, backend):
    y = ""
    for f in reversed(commands(blocks, turns)):
        y = turn(f, y, backend)
    return load((SPIN,)*12, y, backend)


def board(pair, blocks, turns, backend="auto"):
    a, b = map(int, seed(pair, blocks)[:2])
    y = prefix(blocks, turns, backend)
    return Row(y + word(2877+2*a+64*b, 12), 72-len(y))


def source(pair, blocks, turns):
    history = [seed(pair, blocks)]
    for k in range(turns):
        history.append(take(history[-1], RULES[k % 3]))
    return tuple(history)


@dataclass(frozen=True)
class Trace:
    backend: str
    tapes: tuple[str, ...]
    registers: tuple[int, ...]
    crossings: tuple[str, ...]
    alarms: tuple[int, ...]
    sensor: str


def replay(pair, blocks, turns, backend="auto", *, flip=None):
    """Check the raw head, both writes, every crossing and the column word."""
    row = board(pair, blocks, turns, backend)
    drain = len(seed(pair, blocks))
    end = DELAY + (turns-1)*PERIOD + ANCHOR + len(VERTICAL)
    windows = [(t, SENSOR, 1) for t in range(end)]
    for k in range(turns):
        t = DELAY+k*PERIOD
        windows.extend(((t, 2, 6), (t+ANCHOR, START, len(SPATIAL))))
        if 2 <= k < drain and k % 3 == 2:
            windows.append((t+CROSS, 2380, 4))
    windows.append((DELAY+turns*PERIOD, 2, 6))
    windows.sort(key=lambda w: w[0])
    edit = None
    if flip is not None:
        if pair != "11" or flip not in range(len(blocks)) or 2+3*flip >= turns:
            raise ValueError("choose a reached old block on input 11")
        edit = (DELAY+(2+3*flip)*PERIOD+CROSS+13, 2375)
    name, values = sample(row, windows, backend, flip=edit)
    column = "".join(v for v in values if len(v) == 1)
    codes = [v for v in values if len(v) == 6]
    registers = tuple(int(v[2]+v[4]+v[5], 2) for v in codes)
    panels = [v for v in values if len(v) == len(SPATIAL)]
    crossings = tuple(v[0]+v[2]+v[3] for v in values if len(v) == 4)
    alternate = ("01", "10")[int(blocks[flip])] if edit else pair
    wanted = tuple(d + (alternate if edit and j > flip else pair)[::-1]
                   for j, d in enumerate(blocks) if 2+3*j < turns)
    if wanted != crossings:
        raise AssertionError(("crossings", crossings, wanted))
    tapes = source(pair, blocks, turns)
    expected = [ENCODE[int(pair, 2)]]
    for f in commands(blocks, turns):
        expected.append(f[expected[-1]])
    if edit:
        at = 3+3*flip
        other = [ENCODE[int(alternate, 2)]]
        for f in commands(blocks, turns):
            other.append(f[other[-1]])
        expected[at:] = other[at:]
        tapes = tapes[:at] + source(alternate, blocks, turns)[at:]
    if registers != tuple(expected):
        raise AssertionError(("registers", registers, expected))
    for k, (v, panel, tape) in enumerate(zip(codes, panels, tapes)):
        if k < 2:
            head = v[4]
        elif k < drain:
            head = crossings[k//3][0] if k % 3 == 2 else v[0]
        else:
            head = str(1-int(v[2]))
        if head != (tape or "0")[0]:
            raise AssertionError(("head", k, head, tape))
        if (panel == SPATIAL) != (tape == ""):
            raise AssertionError(("spatial", k))
        if column[DELAY+k*PERIOD+MARK] != str(int(bool(tape))):
            raise AssertionError(("clock", k))
    alarms = tuple(positions(column, VERTICAL))
    starts = tuple(DELAY+k*PERIOD+ANCHOR for k, w in enumerate(tapes[:-1]) if not w)
    if alarms != starts:
        raise AssertionError(("vertical", alarms, starts))
    return Trace(name, tapes, registers, crossings, alarms, column)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=("00", "01", "10", "11"))
    parser.add_argument("blocks", help="arbitrary bits, each b contributes the older block b00")
    parser.add_argument("--turns", type=int, default=7)
    parser.add_argument("--flip", type=int, help="on 11 flip site 2375 at this block, counted from zero")
    args = parser.parse_args()
    out = replay(args.pair, args.blocks, args.turns, flip=args.flip)
    print(f"{out.backend}, one orbit")
    print("turn   tick      register    tape")
    for k, (i, w) in enumerate(zip(out.registers, out.tapes)):
        print(f"{k:3d}    {DELAY+k*PERIOD:7d}      {i:03b}      {w or 'ε'}")
    print("Crossings d,b,a", out.crossings)
    print("Alarm starts", out.alarms)


if __name__ == "__main__":
    main()
