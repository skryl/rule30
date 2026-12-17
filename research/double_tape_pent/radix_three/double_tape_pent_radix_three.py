"""Replay three serial admissions on one 69,537-tick Holly return."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import findall

from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import GATE, IN, OUT, ROTATE, permutation
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

THREE = REPO_ROOT / "Rule30" / "DoubleTapePentRadixThree.lean"
REPEAT = (ROTATE,) * 3
CHECK = (0x80,) * 3


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    pins: tuple
    starts: tuple | None


@dataclass(frozen=True)
class Flight:
    commands: tuple
    contacts: tuple


def decode(v, length):
    steps = []
    while v > 1:
        v, d = divmod(v, 3)
        steps.append(d)
    if v != 1 or sum(len(COMMANDS[d]) for d in steps) != length:
        raise ValueError("wrong encoded command count")
    return tuple(steps)


@lru_cache(maxsize=None)
def keys(name, length):
    table = THREE.read_text().split("def " + name + " (", 1)[1].split("][k.val]", 1)[0]
    values = tuple(decode(int(v, 16), length) for v in findall(r"0x[0-9a-f]+", table))
    if len(values) != 16:
        raise ValueError("expected sixteen setting witnesses")
    return values


def route(mask, first):
    """Read a byte in the logical HWC order, with H the high bit."""
    if not isinstance(mask, int) or not 0 <= mask < 256:
        raise ValueError("each admission table must be a byte")
    low, high = (mask & 3) | ((mask >> 2) & 12), ((mask >> 2) & 3) | ((mask >> 4) & 12)
    start = keys("depart", 92) if first else keys("continueCode", 83)
    return start[low] + keys("finish", 97)[high]


def flight(stages, exit_commands):
    commands = list(LAND)
    contacts = []
    for mask, steps in stages:
        commands.extend(q for d in steps for q in COMMANDS[d])
        k = len(commands) - len(LAND)
        contacts.append((59241 + 13*k + 141, 4752 - 6*k - 58, mask))
        commands.extend(GATE)
    commands.extend(exit_commands)
    if len(commands) != 7 + 792:
        raise ValueError("a flight must have exactly 792 commands after landing")
    return Flight(tuple(commands), tuple(contacts))


def compile_turn(masks):
    if len(masks) != 3:
        raise ValueError("three admission tables per turn")
    return flight(((m, route(m, j == 0)) for j, m in enumerate(masks)), permutation("afterGate"))


@lru_cache(maxsize=16)
def tape(commands, backend):
    """The constant launch frame surrounds the requested flight commands."""
    if not commands:
        return ""
    y = load(commands[0], tape(commands[1:], backend), backend)
    y = preload(y, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2) + 2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y + word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y + plate + word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y + "0"*1280, backend)
    if len(y) != PERIOD * len(commands):
        raise AssertionError("incorrect physical support")
    return y


def run_flights(bits, flights, *, flips=(), backend="auto", right="0", scan=False):
    """Sample every pin and its pre/post packets in an uninterrupted orbit.

    flips contains pairs (zero-based turn, zero-based slot). Each specified
    cell toggles after the pin sample. The later pin checks use the actual
    accepted bit. The flight commands never depend on the sampled values.
    """
    flights = tuple(flights)
    if not flights or len(bits) != 3 or set(bits) - {"0", "1"}:
        raise ValueError("expected a nonempty program and three logical bits")
    edits = set()
    for k, j in flips:
        if k not in range(len(flights)) or j not in range(len(flights[k].contacts)):
            raise ValueError("invalid edit coordinates")
        edits.symmetric_difference_update(((k, j),))
    west = tape(tuple(q.commands for q in flights), backend)
    row = Row(west + packet(int(bits, 2) ^ 4), -len(west), right=right)
    points = []
    changes = []
    end = len(flights)*PERIOD
    for k, q in enumerate(flights):
        base = k*PERIOD
        points.extend(((base, 0, 11), (base+ANCHOR, START, len(SPATIAL)),
                       (base+MARK, SENSOR, 1)))
        for j, (t, x, _) in enumerate(q.contacts):
            points.extend(((base+t-141, x+58, 11), (base+t, x, 1), (base+t+93, x-50, 11)))
            if (k, j) in edits:
                changes.append((base+t, x))
    points.append((end, 0, 11))
    if scan:
        points.extend((t, SENSOR, 1) for t in range(end) if t % PERIOD != MARK)
        points.sort()
    actual, data = sample(row, points, backend, flips=changes)
    starts = None
    if scan:
        column = "".join(v for (_, x, w), v in zip(points, data) if (x, w) == (SENSOR, 1))
        starts = tuple(positions(column, VERTICAL))
        data = [v for (t, x, w), v in zip(points, data)
                if (x, w) != (SENSOR, 1) or t % PERIOD == MARK]
    values = iter(data)
    words, pins, alarms = [], [], []
    for k in range(len(flights)+1):
        station = next(values)
        if not station.startswith(packet(int(bits, 2) ^ 4)):
            raise AssertionError(("station", k, bits, station))
        words.append(str(1-int(station[4])) + station[6:8])
        if k == len(flights):
            break
        panel, beat = next(values), next(values)
        if (panel == SPATIAL) != (bits == "000") or int(beat) != (bits != "000"):
            raise AssertionError(("detector", k, bits))
        if bits == "000":
            alarms.append(k*PERIOD+ANCHOR)
        seen = ""
        for j, (_, _, mask) in enumerate(flights[k].contacts):
            pre, fresh, post = next(values), next(values), next(values)
            q = int(bits[1:], 2)
            v = mask >> int(bits, 2) & 1
            if not pre.startswith(packet(IN[q][v])) or int(fresh) != v:
                raise AssertionError(("pin", k, j, pre, fresh))
            seen += fresh
            take = v ^ ((k, j) in edits)
            if not post.startswith(packet(OUT[q][take])):
                raise AssertionError(("recovery", k, j, post))
            bits = bits[1:] + str(take)
        pins.append(seen)
    if scan and starts != tuple(alarms):
        raise AssertionError(("column", starts, alarms))
    return Result(actual, tuple(words), tuple(pins), starts)


def replay(bits, program, **kwargs):
    return run_flights(bits, map(compile_turn, program), **kwargs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("turns", nargs="+", help="three masks, for example 0x80,0x80,0x80")
    parser.add_argument("--flip", nargs=2, type=int, action="append", default=[], metavar=("TURN", "SLOT"))
    parser.add_argument("--scan", action="store_true", help="check every tick at the fixed column")
    args = parser.parse_args()
    try:
        program = [tuple(int(v, 0) for v in s.split(",")) for s in args.turns]
        result = replay(args.bits, program, flips=args.flip, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(result.backend, PERIOD * len(program), "ticks")
    print("turn   input   pins   stored")
    for k, pins in enumerate(result.pins):
        print(f"{k:4d}     {result.packets[k]}    {pins}      {result.packets[k+1]}")
    if args.scan:
        print("alarm starts", result.starts)


if __name__ == "__main__":
    main()
