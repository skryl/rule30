"""Three freshly generated full commands per stationary Holly scan."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import search

from research.double_tape_pent.radix_opcode.double_tape_pent_radix_opcode import KEY, WRITER, Result, action, settings
from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import PINS as SEVEN, compile_turn, fits, padded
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

PINS = tuple((60489+1326*j, 4175-612*j) for j in range(3)) + SEVEN[3:]
ROTATION = ("001",)
SOURCE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixCommands.lean"


@lru_cache(maxsize=1)
def routes():
    text = SOURCE.read_text()

    def read(name, n):
        witness = search(r"def " + name + r" := decode \d+ (0x[0-9a-f]+)", text)[1]
        return tuple(q for d in decode(int(witness, 16), n) for q in COMMANDS[d])

    return read("connector", 77), read("clear", 84)


def writer(tail, future, backend):
    """Remove the high bit so the live packet must supply it."""
    low = load((KEY[0],) + (SPIN,)*5 + tail, future, backend)
    if low[-1] != "0":
        raise AssertionError("incorrect nominal command")
    body = low[:-1]
    y = preload(body + word(_evolve(WRITER, 13), 20), 13, (0,), backend)
    return y, body


@lru_cache(maxsize=20)
def board(program, backend):
    """Install the fixed appendant stream and record three west checks per turn."""
    if not program:
        return "", ()
    future, checks = board(program[1:], backend)
    front, back, _ = settings()
    connector, clear = routes()
    rest = compile_turn(program[0])[len(LAND)+306+84:]
    y, third = writer((back if program[0] else clear) + rest, future, backend)
    y, second = writer(connector + (SPIN,)*18, y, backend)
    y, first = writer(connector + (SPIN,)*18, y, backend)
    target = load(LAND + front + (SPIN,)*18, y, backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2) + 2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y + word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y + plate + word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y + "0"*1280, backend)
    if len(y) != PERIOD*len(program):
        raise AssertionError("incorrect initial support")
    return y, ((first, second, third),) + checks


def replay(initial, rules, turns, *, flips=(), scan=False, backend="auto", right="0",
           strict=True):
    """The input and appendant strings use unpadded source words.

    Slots 0 through 2 are command high bits, 3 is the branch and 4 through
    6 are the outgoing digits. A flip occurs after sampling that cell.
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
        points.extend(((base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1)))
        for (t, x), body in zip(PINS[:3], tails[k]):
            points.extend(((base+t-13, x-13, 20), (base+t, x-len(body), len(body)+1)))
        for t, x in PINS[3:]:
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
        face, beat = next(it), next(it)
        if (face == SPATIAL) != (bits == "000") or int(beat) != (bits != "000"):
            raise AssertionError(("alarm", k, bits))
        if bits == "000":
            alarms.append(k*PERIOD + ANCHOR)
        seen, issued = "", []
        for j, body in enumerate(tails[k]):
            machine, code = next(it), next(it)
            if machine != word(WRITER, 20) or code != body + bits[0]:
                raise AssertionError(("command tape", k, j, machine, code[-19:], bits))
            command = int(code[-19:][::-1], 2)
            if command != KEY[int(bits[0])]:
                raise AssertionError(("opcode", k, j, command))
            issued.append(command)
            seen += code[-1]
            selected = action(bits, int(code[-1]) ^ ((k, j) in edits))
            bits = selected[1:] + selected[0]
        commands.append(tuple(issued))
        for j in range(3, 7):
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
    parser.add_argument("--rules", nargs="+", default=ROTATION)
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "PIN"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    try:
        r = replay(args.initial, args.rules, args.turns, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(r.backend, PERIOD*args.turns, "ticks")
    print("turn   input   three commands        contacts   stored")
    for k, pins in enumerate(r.pins):
        commands = " ".join(map(str, r.commands[k]))
        print(f"{k:4d}     {r.packets[k]}    {commands}    {pins}      {r.packets[k+1]}")
    if args.scan:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
