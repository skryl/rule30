"""Three successive physical writes with live Boolean feedback into cyclic tag."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import findall, search

from research.double_tape_pent.radix_opcode.double_tape_pent_radix_opcode import KEY, WRITER, Result, action
from research.double_tape_pent.radix_commands.double_tape_pent_radix_commands import writer
from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import codes, padded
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

PINS = ((60242, 4289), (61269, 3815), (62296, 3341),
        (63323, 2863), (64348, 2402), (65364, 1921), (66389, 1460),
        (67405, 979), (68430, 518))
SOURCE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixTriple.lean"


@dataclass(frozen=True)
class Op:
    mix: bool
    table: int
    u: bool = False
    v: bool = False
    w: bool = False

    def __post_init__(self):
        bits = (self.mix, self.u, self.v, self.w)
        if not isinstance(self.table, int) or self.table not in range(16):
            raise ValueError("expected a four-bit truth table")
        if any(not isinstance(d, int) or d not in (0, 1) for d in bits):
            raise ValueError("expected binary controls")

    def output(self, a, b):
        return (self.table >> (2*a+b)) & 1


ISSUE = Op(True, 4)
POP = Op(False, 0)
TAG = (ISSUE, POP, POP)
RULES = ("101", "", "")
STARTS = {"", "1", "001", "011"}


@lru_cache(maxsize=1)
def codeset():
    text = SOURCE.read_text()

    def read(name):
        header = search(r"def " + name + r" [^\n]*?decode (\d+) ([\s\S]*?)(?=\ndef |\n\n)", text)
        witnesses = findall(r"0x[0-9a-f]+", header[2])
        return tuple(tuple(q for d in decode(int(n, 16), int(header[1])) for q in COMMANDS[d])
                     for n in witnesses)

    picks = text.split("def pickC ", 1)[1].split("[g.val]", 1)[0]
    rows = findall(r"\[(\d),(\d),(\d),(\d)\]", picks)
    if len(rows) != 16:
        raise ValueError("invalid third stage packet witnesses")
    return ({key: read(key) for key in ("front", "linkCode", "beforeA", "afterA",
                                        "beforeB", "afterB", "beforeC", "afterC")},
            tuple(tuple(map(int, row)) for row in rows))


@lru_cache(maxsize=256)
def controls(op):
    """The operation fixes the routes. The data change only three literal bits."""
    code, _ = codeset()
    a = code["beforeA"][int(not op.mix)] + gate(op.u) + code["afterA"][0] + GATE
    b = code["beforeB"][0] + gate(op.v) + code["afterB"][0] + GATE
    c = code["beforeC"][op.table] + gate(op.w) + code["afterC"][op.table] + GATE
    return a + b + c + tuple(q for d in codes()[3] for q in COMMANDS[d])


@lru_cache(maxsize=20)
def board(program, backend):
    """Install the supplied operand stream and record three west checks per turn."""
    if not program:
        return "", ()
    future, checks = board(program[1:], backend)
    code, _ = codeset()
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


def replay(initial, program, *, flips=(), scan=False, backend="auto", right="0"):
    """A diagnostic flip changes a cell just after sampling.

    Contacts 0 through 2 are the regenerated command bits. The remaining
    contacts are, in order, u A v B w C. The three uppercase letters
    denote generated writes. The input is a padded three-bit string.
    """
    program = tuple(program)
    turns = len(program)
    if not program or len(initial) != 3 or set(initial) - {"0", "1"}:
        raise ValueError("expected three initial bits and at least one operation")
    if any(not isinstance(op, Op) for op in program):
        raise ValueError("expected a sequence of Op values")
    edits = set()
    for k, j in flips:
        if k not in range(turns) or j not in range(9):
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
        for j in (3, 5, 7):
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
        op = program[k]
        parity = (op.mix & a) ^ b
        admitted = []
        for lane, j in enumerate((3, 5, 7)):
            orig = int((op.u, op.v, op.w)[lane])
            if lane == 0:
                lhs, group = parity, 2*c+parity
                index = (2, 4, 1, 5)[2*parity+c]
            elif lane == 1:
                lhs, group = c, 2*c+admitted[0]
                index = (7, 0, 3, 6)[group]
            else:
                lhs, group = op.output(*admitted), 2*admitted[0]+admitted[1]
                index = codeset()[1][op.table][group]
            incoming, pulse, outgoing = next(it), next(it), next(it)
            if (not incoming.startswith(packet(index)) or int(pulse[0]) != orig or
                    pulse[9]+pulse[11:13] != f"{index:03b}"):
                raise AssertionError(("input", k, j, index, incoming, pulse, orig))
            value = orig ^ ((k, j) in edits)
            if not outgoing.startswith(packet(TALLY_OUT[index][value])):
                raise AssertionError(("output", k, j, outgoing))
            digit = lhs ^ value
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
    return Result(actual, tuple(words), tuple(commands), tuple(pins), starts)


def tag(initial, turns, **kwargs):
    """Use ordinary CTS appendants 101, empty, empty on the proven domain."""
    if initial not in STARTS or turns < 1:
        raise ValueError("expected a tape in {1,001,011,empty} and a positive turn count")
    r = replay(padded(initial), [TAG[k % 3] for k in range(turns)], **kwargs)
    if not kwargs.get("flips"):
        w = initial
        for k, pins in enumerate(r.pins):
            if pins[:3] != padded(w):
                raise AssertionError(("read", k, w, pins))
            w = w[1:] + (RULES[k % 3] if w.startswith("1") else "")
            if pins[4::2] != padded(w):
                raise AssertionError(("write", k, w, pins))
    return r


def contact(turns, pin, backend="auto"):
    """Two ordinary input cones differing only at one site on the first visit."""
    if turns < 1 or pin not in (0, 3, 4, 5, 6, 7, 8):
        raise ValueError("expected a positive turn count and a head, data or write site")
    t, x = PINS[pin]
    west, _ = board(tuple(TAG[k % 3] for k in range(turns)), backend)
    row = Row(west + packet(0), -len(west))
    # Include the full light cone of the remaining station and column probes.
    lo, high = t-len(west)-abs(SENSOR), len(west)-t+11
    _, (data,) = sample(row, [(t, lo, high-lo)], backend)
    j = x-lo
    alt = data[:j] + str(1-int(data[j])) + data[j+1:]
    return Row(data, lo), Row(alt, lo)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial")
    parser.add_argument("turns", type=int)
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "PIN"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    try:
        r = tag(args.initial, args.turns, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(r.backend, PERIOD*args.turns, "ticks")
    print("turn   input   three commands        abc uAvBwC   stored")
    for k, pins in enumerate(r.pins):
        commands = " ".join(map(str, r.commands[k]))
        print(f"{k:4d}     {r.packets[k]}    {commands}    {pins[:3]} {pins[3:]}     {r.packets[k+1]}")
    if args.scan:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
