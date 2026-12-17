"""Two read-only heads on Queue with one persistent position.

Both heads follow the same current row. Horizontal sweeps can be
arbitrarily long. The lower head stores a gap or a future contact.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode as install
from research.compass_queue.overview.compass_queue import header
from research.compass.siren.compass_siren import FLAG, body, launch
from research.compass.tally.compass_tally import evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row


class Film:
    """A simulator for the unchanged Rule 30 environment.

    Upper cells come from a clipped moving strip. A lower request is always
    on or beyond the leftmost one, so the exact edge law answers it. Native
    verification separately checks every requested site on a light cone.
    The observer only receives the requested bit.
    """

    def __init__(self, row, d, *, depth=96, stamp=0, verify=False):
        if depth < 4 or row.right != "0" or row.left != "0" or not row.data.startswith("1"):
            raise ValueError("use an unpadded finite seed with two blank tails")
        if row.start+len(row.data) > d+2:
            raise ValueError("the strip must cover the right edge")
        self.row, self.depth, self.stamp = row, depth, stamp
        self.time = 0
        self.bits = evolve(int(cone(row, -depth, d+2)[::-1], 2), stamp)
        self.log = {} if verify else None

    def advance(self, n):
        self.time += n
        if n == 1:
            self.bits ^= self.bits >> 1 | self.bits >> 2
        else:
            self.bits = evolve(self.bits, n)

    def bit(self, ray):
        t = self.time+self.stamp
        if ray >= -self.depth:
            b = (self.bits >> (self.depth+ray)) & 1
        elif ray <= self.row.start-2*t:
            b = int(ray == self.row.start-2*t)
        else:
            raise ValueError("increase the strip depth")
        if self.log is not None:
            self.log[t, t+ray, 1] = str(b)
        return b

    def check(self, backend="auto"):
        if not self.log:
            raise ValueError("enable verification before the walk")
        windows = sorted(self.log)
        name, values = sample(self.row, windows, backend)
        for k, v in zip(windows, values, strict=True):
            if self.log[k] != v:
                raise AssertionError((k, v, self.log[k]))
        return name, len(windows)


def sweep(bit, lower):
    """Compare the current upper gap with a head beyond the left edge."""
    upper = -2
    lit = False
    contact = None
    while True:
        if bit(lower):
            if not lit:
                contact = upper  # diagnostic only
            lit = True
        else:
            lower += 1
        upper -= 1
        if bit(upper):
            break
    while True:
        lower -= 1
        upper += 1
        if bit(upper):
            return lower, lit, contact


def stretch(bit, lower, rate):
    """One doubling or expansion round, with unit moves and coincidences."""
    upper = -2
    while not bit(lower):
        lower += 1
        upper -= 1
    met = lower == upper
    while upper != -2:
        upper += 1
        met |= lower == upper
        for _ in range(rate):
            lower -= 1
            met |= lower == upper
    return lower, met


@dataclass(frozen=True)
class Event:
    slot: int
    start: int
    head: int | None
    contact: int
    seen: int
    pair: bool
    station: int | None
    finish: int


class Reader:
    def __init__(self, film, lower, d, size, firmware=None):
        self.film = film
        self.lower = lower
        self.p = 16*period(d)
        self.reset()
        if firmware is None:
            if size <= 0 or d <= 0 or d % size:
                raise ValueError("need a nonempty rectangular table")
            delay = 2*period(d)-1
            self.follow(delay)
            width = d//size
            self.table = tuple(sum(film.bit(1+i*width+k) << (k+1) for k in range(width))
                               for i in range(size))
            self.follow(self.p-delay)
        else:
            self.table = tuple(firmware)
            self.follow(self.p)
        self.refresh()

    def reset(self):
        while not self.film.bit(self.lower):
            self.lower += 1

    def follow(self, ticks):
        self.film.advance(ticks)
        self.lower -= 2*ticks

    def refresh(self):
        self.lower, hit, _ = sweep(self.film.bit, self.lower)
        if not hit:
            raise AssertionError("expected to start at the left edge")

    def record(self):
        phase = 0
        while True:
            self.follow(self.p)
            phase = (phase+1) % 7
            before = self.lower
            self.lower, hit, ray = sweep(self.film.bit, before)
            if hit:
                # Diagnostic comparison on the final row of this search.
                if self.film.bit(ray) or ray >= -2:
                    raise AssertionError("missing interior low")
                changed = lambda i: 1 if i == ray else self.film.bit(i)
                other, accepted, _ = sweep(changed, before)
                if accepted or other != before:
                    raise AssertionError("the comparison should suppress the record")
                return phase, ray

    def read(self):
        phase, ray = self.record()
        if phase == 1:
            return 1, ray
        if phase == 2:
            phase, ray = self.record()
            if phase == 1:
                return 0, ray
            if phase == 4:
                return None, ray
        raise AssertionError("not a Queue read")

    def append(self, amount):
        self.reset()
        self.lower -= 1
        met = False
        while not met:
            self.lower, met = stretch(self.film.bit, self.lower, 2)
        self.lower, _ = stretch(self.film.bit, self.lower, amount//2)
        station = self.lower  # diagnostic only
        while not self.film.bit(self.lower):
            self.film.advance(1)
        self.refresh()
        return station

    def walk(self, commands):
        slot = 0
        last = False
        for _ in range(commands):
            start = self.film.time
            value, contact = self.read()
            seen = self.film.time
            pair = last and value == 1
            last = value == 1
            amount = self.table[slot] if value == 1 else 0
            station = self.append(amount) if amount else None
            yield Event(slot, start, value, contact, seen, pair, station, self.film.time)
            if value is None:
                return
            slot = (slot+1) % len(self.table)


def observe(row, size, d, commands, *, pad=0, verify=False, depth=96):
    """Load the real program from the header. Extra left padding is allowed."""
    if pad < 0:
        raise ValueError("padding must be nonnegative")
    film = Film(row, d, verify=verify, depth=depth)
    reader = Reader(film, row.start-pad, d, size)
    return list(reader.walk(commands)), film


def compact(word, rules, commands, *, pad=0, verify=False, depth=96):
    """P=32 compact lower carrier with supplied firmware.

    These kernel tests also accept shorter words than the compiler uses.
    A writing one must leave a nonempty survivor, as it does in Siren.
    """
    if not word or not word.endswith("0") or not rules or pad < 0:
        raise ValueError("need nonempty data ending in zero, table and nonnegative padding")
    stamp = 32*launch(0, word)+1
    film = Film(Row("11"), 0, stamp=stamp, verify=verify, depth=depth)
    reader = Reader(film, -2*stamp-pad, 0, len(rules), tuple(map(body, rules)))
    return list(reader.walk(commands)), film


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--long", action="store_true")
    args = parser.parse_args()
    bare = Program(("",))
    full = observe(install(bare, "10", args.backend), 1, len(header(bare)), 3, verify=args.verify)
    short = compact("10", ("11", "", "", ""), 4, verify=args.verify)
    for label, (events, board) in (("Installed empty rule", full), ("Compact pair write", short)):
        print(label)
        for event in events:
            print(event)
        if args.verify:
            print(board.check(args.backend))
    if args.long:
        print("Compact 0110 transfer")
        for event in compact("10", (FLAG, "", "", "", "", ""), 6)[0]:
            print(event)
