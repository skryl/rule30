"""Two independent live FIFO writes per 69,537 ticks of ordinary Rule 30."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import search

from research.double_tape_pent.radix_opcode.double_tape_pent_radix_opcode import KEY, WRITER, Result, action, settings
from research.double_tape_pent.radix_commands.double_tape_pent_radix_commands import PINS as READ, routes, writer
from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import codes
from research.double_tape_pent.radix_three.double_tape_pent_radix_three import decode
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_tally.hidden_tile_holly_tally import OUT as TALLY_OUT, gate
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import GATE, IN, OUT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PINS = READ[:3] + ((64493, 2323), (65778, 1742), (67145, 1099), (68430, 518))
PICK = (0, 6, 3, 7)
CYCLE = ("01", "10", "11", "00")
SOURCE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixPair.lean"


@lru_cache(maxsize=4)
def controls(pair):
    """Both operands change only one literal bit of the fixed instruction list."""
    text = SOURCE.read_text()

    def read(name, n):
        witness = search(r"def " + name + r" := decode \d+ (0x[0-9a-f]+)", text)[1]
        return tuple(q for d in decode(int(witness, 16), n) for q in COMMANDS[d])

    if len(pair) != 2 or set(pair) - {"0", "1"}:
        raise ValueError("expected two binary digits per turn")
    u, v = map(int, pair)
    a = read("beforeA", 80) + gate(u) + read("afterA", 81) + GATE
    b = read("beforeB", 80) + gate(v) + read("afterB", 81) + GATE
    return a + b + tuple(q for d in codes()[3] for q in COMMANDS[d])


def compare(x, y):
    """Two projections of each stream, independently padded with zeros."""
    if set(x+y) - {"0", "1"}:
        raise ValueError("expected two binary strings")
    n = max(len(x), len(y))
    a = "".join(b+b+"00" for b in x.ljust(n, "0"))
    b = "".join(c+"0"+c+"0" for c in y.ljust(n, "0"))
    return tuple(map("".join, zip(a, b)))


@lru_cache(maxsize=20)
def board(program, backend):
    """Install the supplied operand stream and record three west checks per turn."""
    if not program:
        return "", ()
    future, checks = board(program[1:], backend)
    front = settings()[0]
    connector = routes()[0]
    y, third = writer(controls(program[0]), future, backend)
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


def replay(initial, pairs, *, flips=(), scan=False, backend="auto", right="0"):
    """A diagnostic flip changes a cell just after sampling.

    Contacts 0 through 2 are the regenerated command bits. Contacts
    3 and 5 carry u and v. Contacts 4 and 6 are the generated writes.
    """
    program = tuple(pairs)
    turns = len(program)
    if not program or len(initial) != 3 or set(initial) - {"0", "1"}:
        raise ValueError("expected three initial bits and at least one pair")
    for pair in program:
        controls(pair)
    edits = set()
    for k, j in flips:
        if k not in range(turns) or j not in range(7):
            raise ValueError("invalid contact or turn")
        edits.symmetric_difference_update(((k, j),))
    changes = [(k*PERIOD+PINS[j][0], PINS[j][1]) for k, j in sorted(edits)]
    west, tails = board(program, backend)
    bits = initial
    row = Row(west + packet(int(bits, 2) ^ 4), -len(west), right=right)
    points = []
    end = turns*PERIOD
    for k in range(turns):
        base = k*PERIOD
        points.extend(((base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1)))
        for (t, x), body in zip(PINS[:3], tails[k]):
            points.extend(((base+t-13, x-13, 20), (base+t, x-len(body), len(body)+1)))
        for j in (3, 5):
            t, x = PINS[j]
            points.extend(((base+t-234, x+113, 11), (base+t, x, 13),
                           (base+t+91, x-37, 11)))
            t, x = PINS[j+1]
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
        a, b, c = map(int, bits)
        parity = a ^ b
        admitted = []
        for lane, j in enumerate((3, 5)):
            orig = int(program[k][lane])
            lhs = c if lane else parity
            rhs = admitted[0] if lane else c
            index = PICK[2*lhs+rhs]
            incoming, pulse, outgoing = next(it), next(it), next(it)
            if (not incoming.startswith(packet(index)) or int(pulse[0]) != orig or
                    pulse[9]+pulse[11:13] != f"{index:03b}"):
                raise AssertionError(("input", k, j, index, incoming, pulse, orig))
            value = orig ^ ((k, j) in edits)
            if not outgoing.startswith(packet(TALLY_OUT[index][value])):
                raise AssertionError(("output", k, j, outgoing))
            digit = lhs ^ value
            group = 2*c + (admitted[0] if lane else parity)
            before, pin, after = next(it), next(it), next(it)
            if int(pin) != digit or not before.startswith(packet(IN[group][digit])):
                raise AssertionError(("pin", k, j+1, bits, before, pin))
            seen += pulse[0]+pin
            take = digit ^ ((k, j+1) in edits)
            if not after.startswith(packet(OUT[group][take])):
                raise AssertionError(("write", k, j+1, bits, after))
            admitted.append(take)
        bits = str(c) + "".join(map(str, admitted))
        pins.append(seen)
    if scan and starts != tuple(alarms):
        raise AssertionError(("column", starts, alarms))
    return Result(actual, tuple(words), tuple(commands), tuple(pins), starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial")
    parser.add_argument("pairs", nargs="*")
    parser.add_argument("--compare", nargs=2, metavar=("X", "Y"))
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "PIN"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    try:
        if args.pairs and args.compare:
            parser.error("choose direct pairs or --compare")
        pairs = compare(*args.compare) if args.compare else args.pairs
        r = replay(args.initial, pairs, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(r.backend, PERIOD*len(pairs), "ticks")
    print("turn   input   three commands        abc uAvB   stored")
    for k, pins in enumerate(r.pins):
        commands = " ".join(map(str, r.commands[k]))
        print(f"{k:4d}     {r.packets[k]}    {commands}    {pins[:3]} {pins[3:]}     {r.packets[k+1]}")
    if args.scan:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
