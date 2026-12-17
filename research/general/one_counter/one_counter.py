"""Passive, fixed-order one-counter reader for marked cyclic tag programs.

Only Device.feed reads the movie. The simulator, diagnostic log and optional
second native run are outside the reader. See README.md.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode, header, launch
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


@dataclass(frozen=True)
class Table:
    program: Program
    mark: int

    def __post_init__(self):
        if not 0 <= self.mark < len(self.program.rules):
            raise ValueError("mark outside the program")

    @property
    def block(self):
        width = max(2, *map(len, self.program.rules))
        return 32*(width+2)*len(self.program.rules)+1

    @property
    def period(self):
        return Board(0, header(self.program)).P

    def seed(self, word):
        if not binary(word):
            return "0"
        return "0"*((self.block-1)*(len(word)-1))+word


def invert(near, far, bits):
    """Two pending cells. Ignore exactly the last two cells of the row."""
    a, b = next(bits), next(bits)
    for v in bits:
        near, far = a ^ (near | far), near
        yield near
        a, b = b, v


def leading(bits):
    for b in bits:
        yield b
        if b:
            break


@dataclass
class Meter:
    count: int = 0
    debt: bool = False

    def take(self, rate):
        if not self.debt and self.count:
            self.count -= 1
        else:
            self.debt = True
            self.count += rate

    def give(self, rate):
        if self.debt and self.count:
            self.count = max(0, self.count-rate)
        else:
            self.debt = False
            self.count += rate

    def gap(self, x, y, skip):
        for _ in leading(x):
            self.take(0)
        over = self.debt
        self.debt = False
        if not (skip and over):
            for _ in leading(y):
                self.give(1)
        return over

    def width(self, x, y, k, radix):
        for _ in x:
            for _ in range(k):
                self.take(radix)
        over = self.debt
        for _ in y:
            for _ in range(k):
                self.give(radix if over else 1)
        self.debt = False
        return over


class Device:
    """Program-specific finite control with one magnitude and a sign bit."""

    def __init__(self, table):
        self.table = table
        self.unit = table.period//2
        self.block = table.block
        self.radix = 8**self.block
        self.data = tuple(map(body, table.program.rules))
        self.clock = self.phase = self.seven = 0
        self.slot = 1
        self.second = False
        self.mode = "wait"
        self.meter = Meter()

    def advance(self, length):
        self.slot = (self.slot+length) % self.block
        self.phase = (self.phase+1) % len(self.data)

    def uses_row(self):
        return self.mode == "grow" or (not self.clock and self.mode in ("wait", "read"))

    def feed(self, first, second):
        """Accept two rows from ray -1 west. Unused cells pass through."""
        active = self.clock == 0
        self.clock = (self.clock+1) % self.unit
        m = self.meter
        if self.mode in ("hit", "dead"):
            return
        if not active and self.mode != "grow":
            if self.mode == "wait":
                m.count = max(0, m.count-32)
            return
        x, raw = iter(first), iter(second)
        far, near = next(x), next(x)
        next(raw)
        next(raw)
        y = invert(near, far, raw)
        if self.mode == "wait":
            if m.gap(x, y, False):
                self.mode = "read"
                return "opening"
            m.count = max(0, m.count-32)
            return
        b = self.data[self.phase]
        if self.mode == "grow":
            if m.width(x, y, 2*b, self.radix):
                return "scale"
            m.count = max(0, m.count-64)
            self.advance(len(self.table.program.rules[self.phase]))
            self.mode = "wait"
            return "countdown"
        self.seven = (self.seven+1) % 7
        one = not self.second and self.seven == 1
        marked = self.phase == self.table.mark
        write = one and not marked and bool(b)
        if not m.gap(x, y, write):
            return
        r, self.seven = self.seven, 0
        if self.second:
            self.second = False
            if r != 1:
                self.mode = "dead"
                return "empty"
            self.advance(0)
            return "0"
        if r != 1:
            self.second = True
            return "second"
        if marked:
            self.mode = "hit"
        elif write:
            m.count += 32*self.unit*b*8**self.slot
            self.mode = "grow"
        else:
            self.advance(0)
        return "1"

def bits(x):
    """Movie generator with the least significant bit on ray -1."""
    while x:
        yield x & 1
        x >>= 1


def evolve(x):
    return x ^ ((x << 1) | (x << 2))


@dataclass(frozen=True)
class Event:
    tick: int
    phase: int
    label: str
    mode: str
    count: int


def replay(table, word, ticks, *, verify=False, backend="auto", limit=2_000_000):
    """Produce exact ordinary rows with dynamic zero tails.

    Hardware-independent limits protect this demonstration from an
    exponentially large initial patch. They do not enter Device.feed.
    Event ticks label the first row of each pair.
    """
    if ticks < 0:
        raise ValueError("negative tick bound")
    n = table.block*max(0, len(binary(word))-1)+1
    if 3*n > limit.bit_length():
        raise ValueError("movie too wide for this replay limit")
    seed = table.seed(word)
    if 2*table.period*launch(0, seed)+2*ticks+2 > limit:
        raise ValueError("movie too wide for this replay limit")
    row = encode(table.program, seed, backend)
    right = row.start+len(row.data)
    x = int(row.data, 2)
    reader = Device(table)
    checks, expected, events = [], [], []
    for _ in range(table.period):
        x = evolve(x)
    for t in range(table.period, ticks, 2):
        y = evolve(x)
        if verify and reader.uses_row():
            for j, z in ((t, x), (t+1, y)):
                raw = z >> right
                # Include one exterior zero to check the row boundary.
                checks.append((j, j-1-raw.bit_length(), raw.bit_length()+1))
                expected.append("0"+format(raw, "b"))
        q = reader.phase
        event = reader.feed(bits(x >> right), bits(y >> right))
        if event:
            events.append(Event(t, q, event, reader.mode, reader.meter.count))
        if reader.mode in ("hit", "dead"):
            break
        x = evolve(y)
    used = None
    if verify and checks:
        used, actual = sample(row, checks, backend)
        if actual != expected:
            raise AssertionError("independent Rule 30 replay disagrees")
    return reader, events, used, len(checks)


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--rules", default="1,")
    arg.add_argument("--input", default="1")
    arg.add_argument("--mark", type=int, default=1)
    arg.add_argument("--ticks", type=int, default=33000)
    arg.add_argument("--verify", action="store_true")
    args = arg.parse_args()
    table = Table(Program(tuple(args.rules.split(","))), args.mark)
    device, events, backend, n = replay(table, args.input, args.ticks, verify=args.verify)
    for event in events:
        print(event)
    print("Reader mode", device.mode)
    if backend:
        print(backend, "verified", n, "complete rows used by the reader")


if __name__ == "__main__":
    main()
