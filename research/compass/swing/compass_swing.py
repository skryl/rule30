"""A chronological Siren observer with a signed cursor and one ray mark.

The physical replay follows the exact moving-frame Rule 30 recurrence.
The fast model checks the same protocol using proven strobe identities.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import encode as install
from research.compass_queue.overview.compass_queue import header
from research.compass.siren.compass_siren import FLAG, body, encode, launch, target
from research.compass.tally.compass_tally import evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row


@dataclass(frozen=True)
class Event:
    slot: int
    head: int | None
    start: int
    seen: int
    pair: bool
    turns: tuple[int, ...]
    sample: int | None
    mark: int | None
    end: int

    @property
    def lit(self):
        return self.sample == 0


class Physical:
    """All observations are from the current row on a fixed moving strip.

    The finite replay fails if a scan leaves the strip. Optional logs exist
    for a separate comparison with the native light-cone runner only.
    """

    def __init__(self, row, d, *, stamp=0, depth=96, verify=False):
        if depth < 4 or d < 0 or row.right != "0" or row.start+len(row.data) > d+2:
            raise ValueError("need a blank right exterior and a wide enough strip")
        self.p = 16*period(d)
        self.d = d
        self.depth = depth
        self.row = row
        self.stamp = stamp
        self.mask = (1 << (depth-2))-1
        seed = int(cone(row, -depth, d+2)[::-1], 2)
        self.bits = evolve(seed, stamp)
        self.samples = [] if verify else None
        self.clock = 0
        self.position = 0

    def _log(self, tick):
        if self.samples is not None:
            self.samples.append((self.stamp+tick, self.bits))

    def table(self, size):
        if size < 1 or self.d < 1 or self.d % size:
            raise ValueError("need a nonempty rectangular header")
        delay = 2*period(self.d)-1
        self.bits = evolve(self.bits, delay)
        self._log(delay)
        width = self.d//size
        entries = tuple(2*((self.bits >> (self.depth+1+i*width)) & ((1 << width)-1))
                        for i in range(size))
        self.bits = evolve(self.bits, self.p-delay)
        self.clock = 1
        self._log(self.p)
        return entries

    def step(self, speed):
        self.bits = evolve(self.bits, self.p)
        self.clock += 1
        self.position += speed
        self._log(self.clock*self.p)

    def find(self):
        # First one moving left from ray -3.
        first = (self.bits & self.mask).bit_length()
        if not first:
            raise ValueError("increase the strip depth")
        self.mark = first-1-self.depth

    def record(self, speed):
        phase = 0
        while True:
            self.step(speed)
            phase = (phase+1) % 7
            if not (self.bits & self.mask) >> (self.depth+self.mark):
                self.find()
                return phase

    def beats(self, speed, number):
        while number:
            self.step(speed)
            if not (self.bits & self.mask) >> (self.depth+self.mark+1):
                number -= 1

    def sample(self):
        return (self.bits >> (self.depth+self.mark)) & 1

    def home(self):
        if self.position > 0 or self.position % 8:
            raise AssertionError("missed the zero crossing")
        while self.position:
            self.step(8)

    def check(self, backend="auto"):
        if not self.samples:
            raise ValueError("enable verification before replay")
        width = self.depth+self.d+2
        windows = ((t, t-self.depth, width) for t, _ in self.samples)
        name, rows = sample(self.row, windows, backend)
        for (t, bits), row in zip(self.samples, rows, strict=True):
            if int(row[::-1], 2) != bits:
                raise AssertionError(("native strip mismatch", t))
        return name, len(rows)


class Arithmetic:
    """Jump over contacts by their phase law, for large source checks only.

    Here mark is the exponent of the current address, not a physical ray.
    """

    def __init__(self, word):
        self.clock = 1
        self.index = launch(0, word)+1
        self.position = 0

    def find(self):
        self.mark = (self.index & -self.index).bit_length()-1

    def _move(self, n, speed):
        self.position += n*speed
        self.clock += n
        self.index += n

    def record(self, speed):
        gap = 1 << self.mark
        self._move(gap, speed)
        self.find()
        return gap % 7

    def beats(self, speed, number):
        self._move(number << self.mark, speed)

    def sample(self):
        return (self.index >> self.mark) & 1

    def home(self):
        if self.position > 0 or self.position % 8:
            raise AssertionError("missed the zero crossing")
        self._move(-self.position//8, 8)


def read(film, speed):
    h = film.record(speed)
    if h == 1:
        return 1
    if h == 2:
        h = film.record(speed)
        if h == 1:
            return 0
        if h == 4:
            return None
    raise AssertionError("not a valid opening")


def walk(film, table, commands):
    """Use current first contacts and the cursor zero test for all waits."""
    if commands < 0 or not table:
        raise ValueError("need a command bound and nonempty table")
    film.find()
    slot = 0
    previous = False
    for _ in range(commands):
        start = film.clock
        bit = read(film, 0)
        seen = film.clock
        pair = previous and bit == 1
        previous = bit == 1
        amount = table[slot] if bit == 1 else 0
        times, cell, ray = (), None, None
        if amount:
            if amount < 32:
                raise ValueError("output too short for reflected transfer")
            while read(film, 8) is not None:
                pass
            a = film.clock
            film.beats(-8, amount//16)
            cell, ray, b = film.sample(), film.mark, film.clock
            film.beats(8-amount % 16, 1)
            times = a, b, film.clock
            film.home()
            film.find()
        yield Event(slot, bit, start, seen, pair, times, cell, ray, film.clock)
        if bit is None:
            return
        slot = (slot+1) % len(table)


def observe(row, size, d, commands, *, depth=96, verify=False):
    """Full installed Queue, including the physical program header."""
    film = Physical(row, d, depth=depth, verify=verify)
    events = list(walk(film, film.table(size), commands))
    return events, film


def compact(word, rules, commands=1, *, depth=96, verify=False):
    """Supply short firmware externally on the P=32 lower carrier.

    This tests the physical transfer kernel and the contacts, independently
    of the impractically large period of a compiled Siren header.
    """
    stamp = 32*launch(0, word)+1
    film = Physical(Row("11"), 0, stamp=stamp, depth=depth, verify=verify)
    film.step(0)
    events = list(walk(film, tuple(map(body, rules)), commands))
    return events, film


def fast(p, word, commands):
    """Compare the accelerated observer against a direct compiled CTS."""
    q = target(p)
    w = encode(word)
    film = Arithmetic(w)
    table = tuple(map(body, q.program.rules))
    events = []
    states = q.program.states(w, commands)
    origin = launch(0, w)
    for i, event in enumerate(walk(film, table, commands)):
        k, data = next(states)
        expected = int(data[0]) if data else None
        if (event.slot, event.head, event.start) != (k, expected, launch(3*i, data)+(1 << (3*i))-origin):
            raise AssertionError(("wrong opening", i, event))
        out = q.program.rules[k] if expected else ""
        if event.lit != (out == FLAG):
            raise AssertionError(("wrong raw contact", i, event))
        if event.pair != (i > 0 and last.startswith("11")):
            raise AssertionError(("wrong input pair", i, event))
        if film.position or event.end-event.seen != body(out) << (3*(i+len(data))):
            raise AssertionError(("wrong return", i, event))
        last = data
        events.append(event)
    return events


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--word", default="1")
    parser.add_argument("--commands", type=int, default=12)
    parser.add_argument("--physical", action="store_true")
    parser.add_argument("--long", action="store_true", help="compact replay through a marked packet")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = Target(Program(tuple(args.rules.split(","))), args.mark)
    print("Accelerated model, marks are exponents")
    for event in fast(p, args.word, args.commands):
        print(event)
    if args.physical:
        print("Physical replay, marks are moving rays")
        for rule in ("0000", "1000", FLAG):
            entries, physical = compact("1", [rule, "", "", "", ""], 5, verify=True)
            print(rule, entries[0], physical.check(args.backend), "pair on",
                  [e.seen for e in entries if e.pair])
        bare = Program(("",))
        entries, physical = observe(install(bare, "10", args.backend), 1, len(header(bare)), 3,
                                    verify=True)
        print("Empty rule loaded from header", entries, physical.check(args.backend))
    if args.long:
        marked = Target(Program(("",)), 0)
        log, strip = compact("1000", target(marked).program.rules, 5)
        for row, expected in zip(log, fast(marked, "1", 5), strict=True):
            if ((row.head, row.turns, row.sample, row.end) !=
                    (expected.head, expected.turns, expected.sample, expected.end)):
                raise AssertionError("compact packet replay differs from phase law")
            print(row)
        print("Compact packet ticks after installation", strip.clock*strip.p)
