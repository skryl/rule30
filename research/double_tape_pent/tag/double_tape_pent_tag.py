"""A stationary cyclic-tag controller feeding the site-2 Rule 30 clock.

The finite command schedule depends only on the requested number of rounds.
The two input bits change only the initial Pent header. Neither the cyclic
tag simulation nor its result is used in constructing the command tape.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.double_relay.watch_column.double_relay_watch_column import index
from research.double_tape_pent.overview.double_tape_pent import INITIAL, RAW, WIDTH, table
from research.general.orbits.orbits import first, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("0", "1", "001", ""))
WORDS = (("01", "00", "10", "", "11"),
         ("1", "0", "00", "", "10"),
         ("0", "0", "01", "", "1"),
         ("1", "1", "1", "", "001"))
MAPS = ((0, 1, 2, 3, 4), (4, 3, 0, 3, 2),
        (3, 3, 0, 3, 4), (3, 3, 3, 3, 0))
TICKS = 6566


def start(word):
    """Initial Pent label of a two-bit word."""
    if word not in ("00", "01", "10", "11"):
        raise ValueError("expected a two-bit word")
    return WORDS[0].index(word)


@dataclass(frozen=True)
class Geometry:
    rounds: int = 1

    def __post_init__(self):
        if type(self.rounds) is not int or self.rounds < 1:
            raise ValueError("expected a positive number of rounds")

    @property
    def age(self):
        return self.rounds*4*TICKS

    @property
    def pin(self):
        return 29+13*index(self.age)

    @property
    def date(self):
        """First tick of the two-zero pair in the active case."""
        return self.age+53+26*index(self.age)

    def edit(self, k):
        """Toggle the returned singleton after sampling round k, step 2."""
        if k is None:
            return None
        if type(k) is not int or k not in range(self.rounds):
            raise ValueError("edit round out of range")
        return (4*k+2)*TICKS, self.pin


@lru_cache(maxsize=4)
def lower(g, backend):
    """One common western program ending in the same positive Flare key."""
    address = g.pin-17
    wall = "".join(bit(37+j-address) for j in range(9+g.age, address))
    data = wall+f"{9937:017b}"[::-1]
    loops = tuple(table(f) for f in MAPS)
    for _ in range(g.rounds):
        for loop in reversed(loops):
            data = loop.load(data, backend)
    if len(data) != g.pin-9:
        raise AssertionError("unexpected physical tape length")
    return data


def install(word, rounds=1, backend="auto"):
    """Fixed periodic exterior, finite patch [9, pin+46), blank east."""
    g = Geometry(rounds)
    header = f"{INITIAL[start(word)]:046b}"[::-1]
    return Row(lower(g, backend)+header, 9, LEFT)


def read(bits):
    """The physical label is distinguished by a variable length prefix."""
    for q, (v, size) in enumerate(zip(RAW, WIDTH)):
        if packed(bits[:size]) == v:
            return q
    raise AssertionError("invalid Pent mode")


@dataclass(frozen=True)
class Trace:
    labels: tuple[int, ...]
    residuals: tuple[str, ...]
    pins: str
    first_pair_end: int | None
    column: str | None


def replay(word, rounds=1, *, edit=None, extra=11, full=False, backend="auto"):
    """Measure all returns and the entire site-2 two-zero test from tick zero.

    With full=True, also retain every sample for an independent lag-11 test.
    On the intervention tick the header is sampled before applying the edit.
    """
    g = Geometry(rounds)
    flip = g.edit(edit)
    if edit is not None and word != "01":
        raise ValueError("the singleton intervention requires input 01")
    if type(extra) is not int or extra < 0:
        raise ValueError("expected nonnegative extra observation time")
    row = install(word, rounds, backend)
    slots = [(t, g.pin, 41) for t in range(0, g.age+1, TICKS)]
    headers = sample(row, slots, backend, flip=flip)[1]
    labels = tuple(map(read, headers))
    words = tuple(WORDS[i % 4][q] for i, q in enumerate(labels))
    pins = "".join(h[0] for h in headers)
    end = g.date+1+extra
    if full:
        windows = ((t, 2, 1) for t in range(end+1))
        column = "".join(sample(row, windows, backend, flip=flip)[1])
        pos = column.find("00")
        when = None if pos < 0 else pos+1
        if first_break(column) != when:
            raise AssertionError("heartbeat and two-zero test disagree")
    else:
        column = None
        _, when = first(row, "00", end, backend, site=2, flip=flip, vertical=True)
    return Trace(labels, words, pins, when, column)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=("00", "01", "10", "11"))
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--edit", type=int, help="zero-based round on the live branch")
    parser.add_argument("--full", action="store_true", help="retain every column sample")
    args = parser.parse_args()
    layout = Geometry(args.rounds)
    trace = replay(args.word, args.rounds, edit=args.edit, full=args.full)
    print("site", layout.pin, "edit", layout.edit(args.edit))
    for i, (q, w) in enumerate(zip(trace.labels, trace.residuals)):
        print("tick", i*TICKS, "label", q, "residual", w or "ε")
    if trace.column is not None:
        print("site 2 first eleven", trace.column[:11])
        print("first missing high", first_break(trace.column))
    print("site 2 first 00 ends", trace.first_pair_end, "searched through", layout.date+12)
