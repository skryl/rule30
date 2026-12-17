"""Seven editable serial contacts for one three-cell cyclic tag step."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import findall, search

from research.double_tape_pent.radix_three.double_tape_pent_radix_three import Result, decode, tape
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import LAND, PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import IN, OUT, GATE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SIX = ("", "01", "", "011", "001", "11")
PINS = tuple((60474+1326*n, 4190-612*n) for n in range(7))
SOURCE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixSeven.lean"


def padded(v):
    return (v+"000")[:3]


def fits(v):
    return len(v) <= 3 and (not v or v[-1] == "1")


@lru_cache(maxsize=1)
def codes():
    text = SOURCE.read_text()

    def single(name, length=84):
        token = search(r"def " + name + r" := decode \d+ (0x[0-9a-f]+)", text)
        return decode(int(token[1], 16), length)

    body = text.split("def mergeCode ", 1)[1].split("][m.val]", 1)[0]
    choices = tuple(decode(int(v, 16), 84) for v in findall(r"0x[0-9a-f]+", body))
    if len(choices) != 8:
        raise ValueError("missing appendant routes")
    return (single("enterCode"), single("carryCode"), single("clearCode"),
            single("exitCode", 78), choices)


@lru_cache(maxsize=32)
def compile_turn(v):
    if set(v) - {"0", "1"}:
        raise ValueError("nonbinary appendant")
    enter, carry, clear, seal, choices = codes()
    select = choices[int(padded(v), 2) ^ 4]
    groups = (enter, carry, carry, carry if v else clear, select, carry, carry)
    out = list(LAND)
    for block in groups:
        out.extend(q for d in block for q in COMMANDS[d])
        out.extend(GATE)
    out.extend(q for d in seal for q in COMMANDS[d])
    if len(out) != 799:
        raise AssertionError("landing and flight must occupy 799 commands")
    return tuple(out)


def replay(initial, rules, turns, *, flips=(), scan=False, backend="auto", right="0",
           strict=True):
    """Run first, then compare the raw orbit against the admitted digits.

    Input and appendant strings are unpadded. Each flip specifies the turn
    and contact index, both zero-based. The diagnostic runs after sampling
    that one pin. strict=False tests the physical truncation law on overflow.
    """
    rules = tuple(rules)
    if turns < 1 or not rules or set(initial) - {"0", "1"} or not fits(initial):
        raise ValueError("use a positive horizon, some rules and a representable initial tape")
    program = tuple(compile_turn(rules[k % len(rules)]) for k in range(turns))
    edits = set()
    for k, j in flips:
        if k not in range(turns) or j not in range(7):
            raise ValueError("edit outside this replay")
        edits.symmetric_difference_update(((k, j),))
    changes = [(k*PERIOD+PINS[j][0], PINS[j][1]) for k, j in sorted(edits)]
    west = tape(program, backend)
    bits = padded(initial)
    row = Row(west + packet(int(bits, 2) ^ 4), -len(west), right=right)
    end = turns*PERIOD
    points = []
    for k in range(turns):
        base = k*PERIOD
        points.extend(((base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1)))
        for t, x in PINS:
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
    words, pins, alarms = [], [], []
    for k in range(turns+1):
        station = next(it)
        if not station.startswith(packet(int(bits, 2) ^ 4)):
            raise AssertionError(("station", k, station, bits))
        words.append(str(1-int(station[4])) + station[6:8])
        if k == turns:
            break
        face, beat = next(it), next(it)
        if (face == SPATIAL) != (bits == "000") or int(beat) != (bits != "000"):
            raise AssertionError(("alarm", k, face, beat))
        if bits == "000":
            alarms.append(k*PERIOD + ANCHOR)
        seen = ""
        v = rules[k % len(rules)]
        for j in range(7):
            if j == 4:
                following = bits[:2].rstrip("0") + (v if bits[2] == "1" else "")
                if strict and not fits(following):
                    raise ValueError(f"turn {k} exceeds the three-cell domain: {following}")
                bits = padded(following)
            digit = int(bits[0]) if j != 3 or v else 0
            group = int(bits[1:], 2)
            before, pin, after = next(it), next(it), next(it)
            if int(pin) != digit or not before.startswith(packet(IN[group][digit])):
                raise AssertionError(("contact", k, j, bits, before, pin))
            seen += pin
            take = digit ^ ((k, j) in edits)
            if not after.startswith(packet(OUT[group][take])):
                raise AssertionError(("write", k, j, bits, after))
            bits = bits[1:] + str(take)
        pins.append(seen)
    if scan and starts != tuple(alarms):
        raise AssertionError(("column", starts, alarms))
    return Result(actual, tuple(words), tuple(pins), starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", help="empty or a binary word of up to three digits ending in 1")
    parser.add_argument("turns", type=int)
    parser.add_argument("--rules", nargs="+", default=SIX, help="appendants in cyclic order")
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "PIN"))
    parser.add_argument("--scan", action="store_true", help="check the fixed column on every tick")
    args = parser.parse_args()
    try:
        result = replay(args.initial, args.rules, args.turns, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(result.backend, PERIOD*args.turns, "ticks")
    print("turn   input   contacts   stored")
    for k, pins in enumerate(result.pins):
        print(f"{k:4d}     {result.packets[k]}    {pins}      {result.packets[k+1]}")
    if args.scan:
        print("alarm starts", result.starts)


if __name__ == "__main__":
    main()
