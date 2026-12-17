"""Two live data bits return to a Trio station after any pair update."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.trio.forward_loom_braid_trio import station
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map, MAPS

ENTER = 18, 25, 10527612
LEAVE = 9, 17, 130716
TAKE = (0, 4, 1, 3)
UNPACK = (0, 2, 0, 3, 1)
PLACE = (0, 3, 1, 4)
DIRECT = (17233673, 17233790, 17548493, 4232261, 17216882, 17216774, 17254521, 17254437)
SPIN = "0231"


def as_pair(number):
    if number not in range(4):
        raise ValueError("pair indices are 0 through 3")
    return number >> 1, number & 1


def number(bits):
    if len(binary(bits)) != 2:
        raise ValueError("expected two cells in A,B order")
    return int(bits, 2)


def table(f):
    if len(f) != 4 or any(c not in "0123" for c in f):
        raise ValueError("a pair map gives four digits in 0 through 3")
    return tuple(int(c) for c in f)


def instruction(f):
    values = table(f)
    return compile_map(tuple(PLACE[values[i]] for i in UNPACK))


def commands(keys):
    return tuple((13, 19, q) for q in codes(keys))


def module(f, incoming=1):
    if incoming not in (0, 1):
        raise ValueError("incoming pin must be binary")
    yield ENTER
    yield from commands(instruction(f))
    yield 9, 17, LEAVE[2] ^ (1-incoming)


def control(ops, target="", backend="auto"):
    """Undo the full western command boundary, independent of both data bits."""
    width = ticks = bits = 0
    for t, w, q in ops:
        bits = _evolve((bits << w) | q, t)
        width += w
        ticks += t
    if not ticks:
        return target
    return preload(target+word(bits, width), ticks, (0,), backend)


def board(initial, fs, *, east="", right="0", backend="auto"):
    a, b = as_pair(number(initial))
    tape = control((op for f in fs for op in module(f)), backend=backend)
    return Row(tape+station(a, b, 1)+binary(east), -len(tape), right=right)


@dataclass(frozen=True)
class Reading:
    tick: int
    site: int
    pair: str


@dataclass(frozen=True)
class Trace:
    backend: str
    stations: tuple[Reading, ...]
    packets: tuple[tuple[int, ...], ...]


def validate(actual, expected, label):
    if actual != expected:
        raise AssertionError((label, actual, expected))


def cycle(keys, i):
    yield i
    for key in keys:
        i = MAPS[key][i]
        yield i


def slots(fs, t=0, j=0, *, last=True):
    """Sample each command, both ends of the five-state passage and every station."""
    for f in fs:
        yield t, j, 11
        for k, (ticks, width, q) in enumerate(module(f)):
            yield t, j-width, width
            if k % 2 == 1:
                yield t, j, 8
            j += ticks-width
            t += ticks
    if last:
        yield t, j, 11


def changes(n, flips=(), t=0, j=0):
    changes = set()
    for k, pin in flips:
        if k not in range(n) or pin not in ("a", "b"):
            raise ValueError("select an existing round and pin a or b")
        changes.add((157*k+t, j-75*k+(10 if pin == "a" else 6)))
    if len(changes) != len(flips):
        raise ValueError("select distinct pins")
    return sorted(changes)


def decode(views, initial, fs, flips=(), t=0, j=0):
    hits, packets = [], []
    z = number(initial)
    for k, f in enumerate(fs):
        validate(next(views), station(*as_pair(z), 1), ("station", k))
        hits.append(Reading(t, j, format(z, "02b")))
        z ^= 2*((k, "a") in flips) + ((k, "b") in flips)
        path = tuple(cycle(instruction(f), TAKE[z]))
        packets.append(path)
        for i, (ticks, width, q) in enumerate(module(f)):
            validate(next(views), word(q, width), ("command", k, i))
            if i % 2 == 1:
                validate(next(views), word(PACKETS[path[i//2]], 8), ("packet", k, i))
            j += ticks-width
            t += ticks
        z = table(f)[z]
        validate(path[-1], PLACE[z], ("scatter", k))
    validate(next(views), station(*as_pair(z), 1), "terminal station")
    hits.append(Reading(t, j, format(z, "02b")))
    return tuple(hits), tuple(packets)


def replay(initial, fs, *, east="", right="0", flips=(), backend="auto"):
    fs = tuple(fs)
    row = board(initial, fs, east=east, right=right, backend=backend)
    engine, views = sample(row, slots(fs), backend, flips=changes(len(fs), flips))
    return Trace(engine, *decode(iter(views), initial, fs, flips))


def direct(initial, mode, *, pin=1, incoming=1, east="", right="0", backend="auto"):
    """Read the two live answers of the short seventeen-tick instruction."""
    if mode not in range(8) or pin not in (0, 1) or incoming not in (0, 1):
        raise ValueError("expected a mode in 0 through 7 and two binary pins")
    if not pin and mode not in (2, 6, 7):
        raise ValueError("only modes 2, 6, 7 admit the low input")
    a, b = as_pair(number(initial))
    tape = word(DIRECT[mode] ^ incoming, 26)
    row = Row(tape+station(a, b, pin)+binary(east), -26, right=right)
    _, (actual,) = sample(row, [(17, -9, 11)], backend)
    if pin:
        h, l = a ^ (mode >> (1 if b else 2) & 1), b ^ (mode & 1)
    else:
        h, l = a ^ b ^ (mode != 2), int(mode == 6)
    validate(actual, station(h, l, incoming), "direct")
    return actual[10]+actual[6]


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("pair", nargs="?", default="01")
    p.add_argument("maps", nargs="*", help="four digits per pair map in 00,01,10,11 order")
    p.add_argument("--flip", nargs=2, action="append", default=[], metavar=("ROUND", "PIN"))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    result = replay(args.pair, args.maps or [SPIN]*6, backend=args.backend,
                    flips=[(int(k), pin) for k, pin in args.flip])
    for hit in result.stations:
        print(f"Tick {hit.tick:5d}    sites {hit.site+10:5d} {hit.site+6:5d}    pair {hit.pair}")
