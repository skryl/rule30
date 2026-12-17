"""Check eastbound trips and return through an arbitrary row of literal contacts."""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import FINAL, PAIRS, RISE, flight, instruction
from research.cyclic.scan_twin.cyclic_scan_twin import commands, control, table, validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.station.moving_reel_station import (CODE, FORWARD, PERIOD, PROMOTE, ROTATE, SENSOR,
                                 SETTLE, WORDS, literal, step)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PARITY = "3113"
DEFECT = 1589


def contact(b):
    return 10, 16, 32508 if int(b) else 65276


def transfer(bits, b):
    return ("110" if bits[-1] == "1" else "001") if int(b) else bits


def duration(p):
    return PERIOD+70*len(p)


def far(p):
    return PERIOD+60*len(p)


@lru_cache(maxsize=6)
def western(p, mapping, turns, backend, suffix=""):
    """The western initialization uses no information about the three input bits."""
    tape = suffix
    keys = instruction(tuple(CODE[z] for z in table(mapping)))
    for _ in range(turns):
        tape = control(tuple(contact(b) for b in p), tape, backend)
        tape = control((SETTLE,), tape, backend)
        tape = flight(112+6*len(p), tape, backend)
        tape = control((RISE, ROTATE, ROTATE), tape, backend)
        tape = preload(tape, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
        tape = control((FORWARD, PROMOTE, *commands(keys)), tape, backend)
    validate(len(tape), duration(p)*turns+len(suffix), "western width")
    return tape


@dataclass(frozen=True)
class Trace:
    backend: str
    period: int
    radius: int
    visits: tuple
    changes: tuple
    column: str = field(repr=False)


def replay(bits, p, turns=3, mapping=PARITY, *, backend="auto", east="", right="0", flip=None):
    """Optionally toggle one literal contact at (zero-based turn, contact)."""
    if len(binary(bits)) != 3 or turns < 2:
        raise ValueError("supply three initial inputs and at least two turns")
    if flip is not None and not (0 <= flip[0] < turns and 0 <= flip[1] < len(p)):
        raise ValueError("choose a turn and contact within the sampled path")
    p = binary(p)
    tape = western(p, mapping, turns+1, backend)
    row = Row(tape+literal(bits)+binary(east), -len(tape), right=right)
    period = duration(p)
    visits, active, expected, edit = [bits], [], {}, None
    for k in range(turns):
        t = period*k
        expected[t, 0] = literal(bits)
        expected[t+14, -6] = str(rule(*map(int, bits)))
        bits = WORDS[int(mapping[WORDS.index(step(bits))])]
        active.append(int(bits[0]))
        expected[t+DEFECT, SENSOR] = str(1-active[-1])
        for i, c in enumerate(p):
            at, j = t+far(p)+10*i, 6*(len(p)-i)
            expected[at, j-16] = word(contact(c)[2], 16)+literal(bits)
            if flip == (k, i):
                edit = at, j-1
            bits = transfer(bits, int(c) ^ (flip == (k, i)))
        visits.append(bits)
    expected[period*turns, 0] = literal(bits)
    windows = [(t, j, len(s)) for (t, j), s in expected.items() if j != SENSOR]
    windows.extend((t, SENSOR, 1) for t in range(period*turns))
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=edit)
    column = []
    for (t, j, _), s in zip(windows, raw):
        if j == SENSOR:
            column.append(s)
        if (t, j) in expected:
            validate(s, expected[t, j], (t, j))
    changes = tuple(i for i, (a, b) in enumerate(zip(column, column[period:])) if a != b)
    want = tuple(period*k+DEFECT for k in range(turns-1) if active[k] != active[k+1])
    validate(changes, want, "every possible comparison")
    return Trace(mode, period, 6*len(p), tuple(visits), changes, "".join(column))


def background(phase, site):
    return str(14945 >> ((phase-site) % 14) & 1)


@lru_cache(maxsize=2)
def stream_tape(p, backend):
    t = duration(p)
    tail = word(0x3f7e0457, 31)
    width = 48+16*t
    suffix = "".join(background(12, j) for j in range(-width, -31))+tail
    tape = western(p, PARITY, 1, backend, suffix)
    start = -len(tape)
    validate(tape[:16], "".join(background(8, start+i) for i in range(16)), "periodic west")
    west = "".join(background(8, start-i-1) for i in range(14))
    return tape, west


def stream(bits, data, count, *, backend="auto", right="0"):
    """One full parity pass followed by the homogeneous infinite contact stream."""
    if len(binary(bits)) != 3 or count < 1:
        raise ValueError("supply three inputs and a positive sample count")
    p = "11"+binary(data)
    tape, west = stream_tape(p, backend)
    row = Row(tape+literal(bits), -len(tape), left=west, right=right)
    checks = [(14, -6, str(rule(*map(int, bits))))]
    v = 0
    for i, b in enumerate(data):
        at = far(p)+10*(i+2)
        checks.append((at, 6*(len(data)-i)-1, str(1-int(b))+str(v)*3))
        v ^= int(b)
    for i in range(count):
        checks.append((duration(p)+10*i, -6*i-16, word(32508, 16)+str(v ^ (i % 2))*3))
    mode, raw = sample(row, [(t, j, len(q)) for t, j, q in checks], backend)
    for (t, j, want), seen in zip(checks, raw):
        validate(seen, want, (t, j))
    return mode, v, count, -6*(count-1)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", help="literal contacts in encounter order")
    parser.add_argument("--bits", default="000")
    parser.add_argument("--mapping", default=PARITY)
    parser.add_argument("--turns", type=int, default=3)
    parser.add_argument("--flip", type=int, nargs=2, metavar=("TURN", "CONTACT"))
    parser.add_argument("--stream", type=int, help="add two leading contacts and check this many later toggles")
    args = parser.parse_args()
    try:
        flip = tuple(args.flip) if args.flip else None
        if args.stream is None:
            print(replay(args.bits, args.p, args.turns, args.mapping, flip=flip))
        elif flip is not None or args.mapping != PARITY:
            parser.error("stream uses an unedited parity pass")
        else:
            print(stream(args.bits, args.p, args.stream))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
