"""Check an exact two-layer Rule 110 event on a single Rule 30 column."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import FINAL, PAIRS, RISE, flight, instruction
from research.cyclic.scan_twin.cyclic_scan_twin import commands, control, table, validate
from research.hidden_tile.holly.hidden_tile_holly import SPIN, compile_table, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.contact.moving_reel_contact import SITE, TICK
from research.moving_reel.loop.moving_reel_loop import NOZZLE, TABLE
from research.moving_reel.station.moving_reel_station import (ANCHOR, CODE, FORWARD, PERIOD, PROMOTE, ROTATE,
                                 SENSOR, SETTLE, literal, western)
from research.moving_reel.sweep.moving_reel_sweep import block, pairs, rail
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

MASK, OPEN, COPY, CLEAR = "2022", "2122", "2212", "2222"
COLUMN = SITE+SENSOR
LENGTH = 8*PERIOD+4096


def date(n):
    return TICK+(n+8)*PERIOD+ANCHOR


def end(n):
    return TICK+(n+17)*PERIOD


def match(column, signature):
    """Check all starts, including overlaps. The final bit must be low."""
    if not signature or signature[-1] != "0":
        raise ValueError("expected a nonempty word ending in zero")
    hits = []
    i = column.find(signature)
    while i >= 0:
        hits.append(i)
        i = column.find(signature, i+1)
    return tuple(hits)


@lru_cache(maxsize=2)
def pattern(backend):
    tape = western((OPEN,)+(COPY,)*8, backend)
    row = Row(tape+literal("000"), -len(tape))
    _, values = sample(row, ((ANCHOR+i, SENSOR, 1) for i in range(LENGTH)), backend)
    return "".join(values)


@lru_cache(maxsize=3)
def prepare(n, backend, full):
    """Start at the terminal wall, undoing each fixed gate in reverse."""
    width = -SENSOR+4*end(n)+2 if full else -SENSOR
    e = western((CLEAR,), backend)[-947:]
    tape = (("10" if width % 2 == 0 else "01")*((width+1)//2))[:width-947]+e
    for mapping in (COPY,)*8+(OPEN,)+(MASK,)*(8+n):
        keys = instruction(tuple(CODE[z] for z in table(mapping)))
        tape = control((SETTLE,), tape, backend)
        tape = flight(112, tape, backend)
        tape = control((RISE, ROTATE, ROTATE), tape, backend)
        tape = preload(tape, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
        tape = control((FORWARD, PROMOTE, *commands(keys)), tape, backend)
    validate(len(tape), width+(17+n)*PERIOD, "station program")
    validate(tape[-4:], "1111", "gate header")
    return tape


@lru_cache(maxsize=4)
def source(b, c, d, e, n, backend, full):
    tape = prepare(n, backend, full)
    phase = d ^ e
    fs = block(b, c, d)+block(c, d, e)[:-1]+(TABLE[phase],)
    keys = tuple(q for f in fs for qs, _ in compile_table(f) for q in qs)
    q = NOZZLE[phase]
    border = tuple(_evolve(q, t) & 3 for t in range(15))
    target = preload(tape[:-4], 15, border, backend)+word(q, 25)
    tape = load(keys+(SPIN, SPIN), target, backend)
    return preload(tape, 80, pairs(), backend)


def board(bits, n=0, backend="auto", *, full=True):
    if len(binary(bits)) != 5 or n < 0:
        raise ValueError("supply five letters and a nonnegative delay")
    a, b, c, d, e = map(int, bits)
    y = source(b, c, d, e, n, backend, full)
    radius = (5 if full else 1)*end(n)-COLUMN
    validate(len(y)+114, radius+2*int(full), "compiled width")
    if full:
        validate(y[:3], "101" if radius % 2 == 0 else "010", "alternating prefix")
        y = y[2:]
    return Row(y+rail(a, b, c), -radius, left="01" if radius % 2 == 0 else "10")


@dataclass(frozen=True)
class Trace:
    backend: str
    triple: str
    answer: int
    starts: tuple
    radius: int


def replay(bits, n=0, backend="auto", *, full=True):
    """The reduced cone covers the same observations through wall formation."""
    seed = board(bits, n, backend, full=full)
    signature = pattern(backend)
    source_bits = tuple(map(int, bits))
    triple = tuple(rule(*source_bits[j:j+3]) for j in range(3))
    letters = "".join(map(str, triple))
    result = rule(*triple)
    horizon = end(n)+(256 if full else 0)
    points = [(t, COLUMN, 1) for t in range(horizon+1)]
    check = {(11, -1): str(triple[0]), (TICK, SITE): literal(letters),
             (TICK+14, SITE-6): str(result)}
    points.extend((t, j, len(w)) for (t, j), w in check.items())
    points.sort()
    mode, values = sample(seed, points, backend)
    column = []
    for (t, j, _), v in zip(points, values):
        if j == COLUMN:
            column.append(v)
        else:
            validate(v, check[t, j], (t, j))
    validate(set(column[end(n):]), {"1"}, "terminal high")
    hits = match("".join(column), signature)
    validate(hits, () if result else (date(n),), "single-column event")
    return Trace(mode, letters, result, hits, -seed.start)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="*", default=["01101", "11101"])
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--cone", action="store_true", help="check only through wall formation")
    args = parser.parse_args()
    try:
        for bits in args.bits:
            print(bits, replay(bits, args.delay, full=not args.cone))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
