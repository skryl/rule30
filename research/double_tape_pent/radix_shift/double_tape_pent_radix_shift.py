"""Live head and occupancy commands place two literals in a cyclic-tag queue."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import search

from research.double_tape_pent.radix_commands.double_tape_pent_radix_commands import writer
from research.double_tape_pent.radix_opcode.double_tape_pent_radix_opcode import KEY, WRITER, Result, action
from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import codes, padded
from research.double_tape_pent.radix_three.double_tape_pent_radix_three import decode
from research.double_tape_pent.radix_triple.double_tape_pent_radix_triple import (
    PINS, POP, codeset as reader, controls as regular,
)
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_tally.hidden_tile_holly_tally import OUT as TALLY_OUT, gate
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import GATE, IN, OUT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SOURCE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixShift.lean"
FOLLOW = ((0, 3), (1, 2), (2, 6), (2, 2), (4, 0), (4, 1), (6, 0), (4, 4))


@lru_cache(maxsize=1)
def codeset():
    text = SOURCE.read_text()

    def read(name):
        section = search(r"def " + name + r" := decode (\d+) (0x[0-9a-f]+)", text)
        return tuple(q for d in decode(int(section[2], 16), int(section[1])) for q in COMMANDS[d])

    return {name: read(name) for name in ("pre1", "pre2", "pre3", "post1", "post2", "post3")}


@lru_cache(maxsize=5)
def controls(op):
    if op is None:
        return regular(POP)
    u, v = op
    code = codeset()
    pulse = gate(v)
    select = pulse[:19] + (10131,) + pulse[20:]
    a = code["pre1"] + gate(u) + code["post1"] + GATE
    b = code["pre2"] + select + code["post2"] + GATE
    c = code["pre3"] + gate(0) + code["post3"] + GATE
    return a + b + c + tuple(q for d in codes()[3] for q in COMMANDS[d])


def schedule(x, y, turns):
    """Pair the supplied bits, without using the starting packet or a tape trajectory."""
    if not x or len(x) != len(y) or set(x+y) - {"0", "1"} or turns < 1:
        raise ValueError("expected equally long nonempty binary words and positive turn count")
    return tuple((int(x[k//2 % len(x)]), int(y[k//2 % len(y)])) if k % 2 == 0 else None
                 for k in range(turns))


@lru_cache(maxsize=20)
def board(program, backend):
    """Install the supplied operand stream and record three west checks per turn."""
    if not program:
        return "", ()
    future, checks = board(program[1:], backend)
    code, _ = reader()
    front, connector = code["front"][0], code["linkCode"][0]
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


def source(x, y):
    """Ordinary list-of-appendants reference used only after simulation."""
    return tuple(s for a, b in zip(x, y) for s in ((a+b).rstrip("0"), ""))


def replay(x, y, start="11", *, turns=None, flips=(), scan=False, backend="auto", right="0"):
    """The pin order is head, occupancy, third, u, X, v, Y, zero, Z."""
    if start not in ("", "1", "01", "11"):
        raise ValueError("start must be empty, 1, 01 or 11")
    turns = turns if turns is not None else 2*len(x)+3
    program = schedule(x, y, turns)
    edits = set()
    for k, j in flips:
        if k not in range(turns) or k % 2 or j not in (0, 3, 5, 6, 8):
            raise ValueError("change a productive head, input or one of the two pending writes")
        edits.symmetric_difference_update(((k, j),))
    changes = [(k*PERIOD+PINS[j][0], PINS[j][1]) for k, j in sorted(edits)]
    west, tails = board(program, backend)
    bits = padded(start)
    row = Row(west + packet(int(bits, 2) ^ 4), -len(west), right=right)
    points = []
    end = turns*PERIOD
    for k in range(turns):
        base = k*PERIOD
        points.extend(((base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1)))
        for (t, site), body in zip(PINS[:3], tails[k]):
            points.extend(((base+t-13, site-13, 20), (base+t, site-len(body), len(body)+1)))
        for j in (3, 5, 7):
            t, site = PINS[j]
            points.extend(((base+t-234, site+113, 11), (base+t, site, 13),
                           (base+t+91, site-37, 11)))
            t, site = PINS[j+1]
            points.extend(((base+t-141, site+58, 11), (base+t, site, 1), (base+t+93, site-50, 11)))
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
        op = program[k]
        if (a, b) != (1, 1) and any((k, j) in edits for j in (6, 8)):
            raise ValueError("changing pending writes requires the active two-digit packet 11")
        if op is not None:
            u, v = op[0] ^ ((k, 3) in edits), op[1] ^ ((k, 5) in edits)
        admitted = []
        for lane, j in enumerate((3, 5, 7)):
            if op is None:
                orig = 0
                if lane == 0:
                    group, index, digit = 2*c+b, (2, 4, 1, 5)[2*b+c], b
                elif lane == 1:
                    group, index, digit = 2*c+b, (7, 0, 3, 6)[2*c+b], c
                else:
                    group, index, digit = 2*b+c, reader()[1][0][2*b+c], 0
            else:
                orig = (op[0], op[1], 0)[lane]
                if lane == 0:
                    index = (0, 3, 6, 7)[2*a+b]
                    group = 2*(a & b)+(a & (1-b | u))
                    digit = b | (a & u)
                elif lane == 1:
                    index = (3, 3, 7, 7, 2, 4, 5, 0)[4*a+2*b+u]
                    group = 2*admitted[0]+(a & b & v)
                    digit = a & (u if b else v)
                else:
                    digit = a & b & v
                    group = 2*admitted[0]+admitted[1]
                    index = (0, 0, 1, 0, 2, 3, 4, 5)[2*group+digit]
            incoming, pulse, outgoing = next(it), next(it), next(it)
            if (not incoming.startswith(packet(index)) or int(pulse[0]) != orig or
                    pulse[9]+pulse[11:13] != f"{index:03b}"):
                raise AssertionError(("input", k, j, index, incoming, pulse, orig))
            value = orig ^ ((k, j) in edits)
            target = FOLLOW if op is not None and lane == 1 else TALLY_OUT
            if not outgoing.startswith(packet(target[index][value])):
                raise AssertionError(("output", k, j, outgoing))
            before, pin, after = next(it), next(it), next(it)
            if int(pin) != digit or not before.startswith(packet(IN[group][digit])):
                raise AssertionError(("pin", k, j+1, bits, before, pin))
            seen += pulse[0]+pin
            take = digit ^ ((k, j+1) in edits)
            if not after.startswith(packet(OUT[group][take])):
                raise AssertionError(("write", k, j+1, bits, after))
            admitted.append(take)
        bits = "".join(map(str, admitted))
        pins.append(seen)
    if scan and starts != tuple(alarms):
        raise AssertionError(("column", starts, alarms))
    if not edits:
        reference = source(x, y)
        w = start
        for k, state in enumerate(words):
            if state != padded(w):
                raise AssertionError(("CTS", k, w, state))
            w = w[1:] + (reference[k % len(reference)] if w.startswith("1") else "")
    return Result(actual, tuple(words), tuple(commands), tuple(pins), starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("y")
    parser.add_argument("--start", default="11")
    parser.add_argument("--turns", type=int)
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "PIN"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    try:
        r = replay(args.x, args.y, args.start, turns=args.turns, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(r.backend, PERIOD*len(r.pins), "ticks")
    print("turn   input   commands  uXvY0Z   stored")
    for k, pins in enumerate(r.pins):
        print(f"{k:4d}     {r.packets[k]}       {pins[:3]}     {pins[3:]}     {r.packets[k+1]}")
    if args.scan:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
