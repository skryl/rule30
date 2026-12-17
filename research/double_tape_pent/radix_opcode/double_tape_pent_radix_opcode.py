"""A generated queue digit selects the next full Holly command."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import search

from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import PINS as SEVEN, SIX, compile_turn, fits, padded
from research.double_tape_pent.radix_three.double_tape_pent_radix_three import decode
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import IN, OUT
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

PINS = ((60489, 4175),) + SEVEN[1:]
KEY = (104507, 366651)
WRITER = 91016
SOURCE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixOpcodeWord.lean"


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    commands: tuple
    pins: tuple
    starts: tuple | None


@lru_cache(maxsize=1)
def settings():
    text = SOURCE.read_text()

    def read(name, n):
        witness = search(r"def " + name + r" := decode \d+ (0x[0-9a-f]+)", text)[1]
        return tuple(q for d in decode(int(witness, 16), n) for q in COMMANDS[d])

    action = tuple(map(int, search(r"def action [^\n]+ := \[([0-9,]+)\]", text)[1].split(",")))
    return read("front", 77), read("back", 84), action


def action(bits, value):
    """Resulting logical label if the next instruction's high bit is set to value."""
    i = int(bits, 2) ^ 4
    return format(settings()[2][2*i+value] ^ 4, "03b")


@lru_cache(maxsize=20)
def board(program, backend):
    """Return the raw west and the expected lower command tapes per turn.

    No packet, current queue or branch choice participates in construction.
    """
    if not program:
        return "", ()
    future, checks = board(program[1:], backend)
    front, back, _ = settings()
    rest = compile_turn(program[0])[len(LAND)+102+84:]
    zero = load((KEY[0],) + (SPIN,)*5 + back + rest, future, backend)
    if zero[-1] != "0":
        raise AssertionError("incorrect nominal command")
    # Leave the rightmost command cell to the live writer.
    body = zero[:-1]
    high = _evolve(WRITER, 13)
    y = preload(body + word(high, 20), 13, (0,), backend)
    target = load(LAND + front + (SPIN,)*18, y, backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2) + 2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y + word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y + plate + word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y + "0"*1280, backend)
    if len(y) != PERIOD*len(program):
        raise AssertionError("incorrect initial support")
    return y, (body,) + checks


def replay(initial, rules, turns, *, flips=(), scan=False, backend="auto", right="0",
           strict=True):
    """The input and appendant strings use unpadded source words.

    A flip (turn, 0) changes the generated instruction's high bit.
    A flip (turn, 4) changes the leading output digit before the next scan.
    """
    rules = tuple(rules)
    if turns < 1 or not rules or set(initial) - {"0", "1"} or not fits(initial):
        raise ValueError("use a positive horizon, some rules and a representable initial tape")
    program = tuple(rules[k % len(rules)] for k in range(turns))
    edits = set()
    for k, j in flips:
        if k not in range(turns) or j not in range(7):
            raise ValueError("invalid contact or turn")
        edits.symmetric_difference_update(((k, j),))
    changes = [(k*PERIOD+PINS[j][0], PINS[j][1]) for k, j in sorted(edits)]
    west, tails = board(program, backend)
    bits = padded(initial)
    row = Row(west + packet(int(bits, 2) ^ 4), -len(west), right=right)
    points = []
    end = turns*PERIOD
    for k in range(turns):
        base = k*PERIOD
        n = len(tails[k])+1
        points.extend(((base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1), (base+60476, 4162, 20),
                       (base+60489, 4176-n, n)))
        for t, x in PINS[1:]:
            points.extend(((base+t-141, x+58, 11), (base+t, x, 1), (base+t+93, x-50, 11)))
    points.append((end, 0, 11))
    if scan:
        points.extend((t, SENSOR, 1) for t in range(end) if t % PERIOD != MARK)
        points.sort()
    actual, values = sample(row, points, backend, flips=changes)
    starts = None
    if scan:
        column = "".join(v for (_, x, w), v in zip(points, values) if (x, w) == (SENSOR, 1))
        starts = tuple(positions(column, VERTICAL))
        values = [v for (t, x, w), v in zip(points, values)
                  if (x, w) != (SENSOR, 1) or t % PERIOD == MARK]
    it = iter(values)
    words, pins, commands, alarms = [], [], [], []
    for k in range(turns+1):
        station = next(it)
        if not station.startswith(packet(int(bits, 2) ^ 4)):
            raise AssertionError(("station", k, station, bits))
        words.append(str(1-int(station[4])) + station[6:8])
        if k == turns:
            break
        face, beat, machine, code = next(it), next(it), next(it), next(it)
        if (face == SPATIAL) != (bits == "000") or int(beat) != (bits != "000"):
            raise AssertionError(("alarm", k, bits))
        if bits == "000":
            alarms.append(k*PERIOD + ANCHOR)
        if machine != word(WRITER, 20) or code != tails[k] + bits[0]:
            raise AssertionError(("command tape", k, machine, code[-19:], bits))
        command = int(code[-19:][::-1], 2)
        if command != KEY[int(bits[0])]:
            raise AssertionError(("opcode", command))
        commands.append(command)
        seen = code[-1]
        selected = action(bits, int(seen) ^ ((k, 0) in edits))
        bits = selected[1:] + selected[0]
        for j in range(1, 7):
            if j == 4:
                out = bits[:2].rstrip("0") + (program[k] if bits[2] == "1" else "")
                if strict and not fits(out):
                    raise ValueError(f"turn {k} exceeds the three-cell domain: {out}")
                bits = padded(out)
            digit = int(bits[0]) if j != 3 or program[k] else 0
            group = int(bits[1:], 2)
            before, pin, after = next(it), next(it), next(it)
            if int(pin) != digit or not before.startswith(packet(IN[group][digit])):
                raise AssertionError(("pin", k, j, bits, before, pin))
            seen += pin
            take = digit ^ ((k, j) in edits)
            if not after.startswith(packet(OUT[group][take])):
                raise AssertionError(("write", k, j, bits, after))
            bits = bits[1:] + str(take)
        pins.append(seen)
    if scan and starts != tuple(alarms):
        raise AssertionError(("column", starts, alarms))
    return Result(actual, tuple(words), tuple(commands), tuple(pins), starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial")
    parser.add_argument("turns", type=int)
    parser.add_argument("--rules", nargs="+", default=SIX)
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "PIN"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    try:
        r = replay(args.initial, args.rules, args.turns, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(r.backend, PERIOD*args.turns, "ticks")
    print("turn   input   command   contacts   stored")
    for k, pins in enumerate(r.pins):
        print(f"{k:4d}     {r.packets[k]}    {r.commands[k]:6d}    {pins}      {r.packets[k+1]}")
    if args.scan:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
