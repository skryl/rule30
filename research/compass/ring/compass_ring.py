"""Three raw program lines, a moving cyclic queue and first-return observations."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.pilot.watch_head_pilot import BASE, P, seed

PILOT = Program(("10", "01", ""))
LINES = (69, 85, 119)
TRIPLES = {"000": None, "101": (0, "0"), "010": (0, "1"), "011": (1, "0"),
           "100": (1, "1"), "111": (2, "0"), "110": (2, "1")}


def digit(bit, successor):
    return {"": 10, "0": 12, "1": 6}[successor]+2*int(bit)


def body(word):
    n, successor = 12, ""
    for bit in reversed(binary(word)):
        n, successor = digit(bit, successor)+16*n, bit
    return n


def launch(j, word):
    if j < 0:
        raise ValueError("negative address")
    return (body(word)+1) << (4*j)


def encode(word, backend="auto"):
    """The whole finite patch with the fixed right period."""
    return seed(launch(0, word), backend)


def bank(program):
    if len(program.rules) != 3:
        raise ValueError("expected exactly three rules")
    return tuple((body(v)-12, body("0"+v)-208, body("1"+v)-208) if v else None
                 for v in program.rules)


def move(x, width, ticks):
    """Evolve [-width,149] exactly. The 143 sites from 7 on repeat."""
    n = width+150
    mask = (1 << n)-1
    for _ in range(ticks):
        full = x | (((x >> (n-143)) & 3) << n)
        x = (x ^ (full >> 1 | full >> 2)) & mask
    return x


def raw(row, width):
    return int(cone(row, -width, 150)[::-1], 2)


def strip(bits, width):
    """All sites above 149 continue the measured complete period."""
    return Row(bits, -width, "0", bits[-143:])


def clipped(row, ticks, width):
    x = move(raw(row, width), width, ticks)
    return strip(f"{x:0{width+150}b}"[::-1], width)


@lru_cache(maxsize=128)
def distance(j):
    """Board calibration, independent of all tape and program data."""
    width = 64
    while True:
        x = move(raw(BASE, width), width, P << j) & ((1 << width)-1)
        if x:
            return width+1-x.bit_length()
        width *= 2


def verify(row, samples, width, backend="auto", chunk=8192):
    """Check every measured bit against exact Rule 30 light cones.

    At chunk boundaries keep the entire moving strip and its periodic
    continuation. No omitted bit on the left can enter this region.
    """
    if chunk < 1 or not samples:
        raise ValueError("need observations and a positive chunk size")
    keys = sorted(samples)
    t = i = 0
    while i < len(keys):
        stop = min(t+chunk, keys[-1][0])
        start = i
        windows = []
        while i < len(keys) and keys[i][0] <= stop:
            u, r, length = keys[i]
            if not (-width <= r < r+length <= 150):
                raise ValueError("sample outside verified interval")
            windows.append((u-t, r+u-t, length))
            i += 1
        windows.append((stop-t, stop-t-width, width+150))
        used, got = sample(row, windows, backend)
        for key, bits in zip(keys[start:i], got[:-1], strict=True):
            if samples[key] != bits:
                raise AssertionError(("measurement mismatch", key, bits))
        row, t = strip(got[-1], width), stop
    return used


@dataclass(frozen=True)
class Launch:
    tick: int
    address: int
    bit: str | None
    lines: tuple[int, ...]
    triple: str


@dataclass(frozen=True)
class Event:
    head: Launch
    popped: int
    search: tuple[Launch, ...]
    count: int
    saved: str
    end: int


class Observer:
    """Read only the measured moving cells and the three constant count triples."""

    def __init__(self, row, table, width=128):
        self.row = row
        self.table = table
        self.width = width
        self.tick = self.current = 0
        self.cache = {0: raw(row, width)}
        self.samples = {}

    def window(self, tick, r, n=1):
        if r < -self.width or r+n > 150:
            raise ValueError("replay strip too narrow")
        if tick not in self.cache:
            k = 0 if tick < self.current else self.current
            self.cache[tick] = move(self.cache[k], self.width, tick-k)
            self.current = max(tick, self.current)
        x = (self.cache[tick] >> (r+self.width)) & ((1 << n)-1)
        bits = f"{x:0{n}b}"[::-1]
        self.samples[tick, r, n] = bits
        return bits

    def band(self, tick, j):
        d = distance(4*j)
        return self.window(tick, 1-d, d-2)

    def wait(self, tick, j, target=None):
        if target is None:
            target = "0"*(distance(4*j)-3)+"1"
        while True:
            tick += P
            if self.band(tick, j) == target:
                return tick

    def launch(self, tick):
        empty, zero, one = (int(self.window(tick, i)) for i in (2, 15, 142))
        if empty+zero+one != 1:
            raise AssertionError(("invalid head signals", tick, empty, zero, one))
        data = None if empty else str(one)
        lines = tuple(int(self.window(tick, i)) for i in LINES)
        if sum(lines) != one:
            raise AssertionError(("invalid program lines", tick, lines))
        triple = self.window(tick, 70, 3)
        j = 0
        while self.window(tick, -distance(4*j)) == "0":
            j += 1
        if self.band(tick, j) != "0"*(distance(4*j)-3)+"1":
            raise AssertionError(("invalid address", tick, j))
        return Launch(tick, j, data, lines, triple)

    def observe(self):
        """No input word, source phase or command time is supplied."""
        head = self.launch(self.tick)
        if head.bit is None:
            return Event(head, self.tick, (), 0, "", self.tick)
        choice = self.table[head.lines.index(1)] if any(head.lines) else None
        start = t = self.wait(self.tick, head.address+1)
        search, count, saved = [], 0, ""
        if choice is not None:
            if self.window(t, 2) == "1":
                j, count = head.address+1, choice[0]
            else:
                while self.window(t, 2) == "0":
                    last = self.launch(t)
                    search.append(last)
                    t = self.wait(t, last.address+1)
                j, count = last.address, choice[1+int(last.bit)]
                saved = self.band(start, j)
            for _ in range(count):
                t = self.wait(t, j)
            if saved:
                t = self.wait(t, j, saved)
        self.tick = t
        return Event(head, start, tuple(search), count, saved, t)


def check(program, word, events):
    """Check the physical observations against a separate CTS calculation."""
    base = launch(0, word)
    for j, (e, (p, tape)) in enumerate(zip(events, program.states(word, len(events)-1), strict=True)):
        start = P*(launch(j, tape)-base)
        head = tape[:1] or None
        lines = tuple(int(i == p and head == "1") for i in range(3))
        if (e.head.tick, e.head.address, e.head.bit, e.head.lines) != (start, j, head, lines):
            raise AssertionError(("head", j, e))
        if TRIPLES[e.head.triple] != ((p, head) if head else None):
            raise AssertionError(("triple", j, e))
        if not head:
            if e.end != start:
                raise AssertionError("empty launch advanced")
            continue
        prod = program.rules[p] if head == "1" else ""
        pop = P*(launch(j+1, tape[1:])-base)
        end = P*(launch(j+1, tape[1:]+prod)-base)
        if (e.popped, e.end) != (pop, end):
            raise AssertionError(("incorrect return", j, e, pop, end))
        if "".join(s.bit for s in e.search) != (tape[1:] if prod else ""):
            raise AssertionError(("end search", j, e))


def replay(program, word, steps=1, backend="auto", *, clip=False, width=128):
    if steps < 1 or width < 1:
        raise ValueError("need positive sample count and width")
    table = bank(program)
    if clip:
        # Prove the same initial moving strip independently with chunked cones.
        t = P*launch(0, word)+1
        x = clipped(BASE, t, width)
        verify(BASE, {(t, -width, width+150): x.data}, width, backend)
    else:
        x = encode(word, backend)
    obs = Observer(x, table, width)
    events = []
    for _ in range(steps):
        e = obs.observe()
        events.append(e)
        if e.head.bit is None:
            break
    check(program, word, events)
    return verify(x, obs.samples, width, backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="10,01,", help="three comma-separated binary words")
    parser.add_argument("--word", default="001")
    parser.add_argument("--steps", type=int, default=4)
    parser.add_argument("--full", action="store_true", help="materialize the complete initial patch")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    used, events = replay(Program(tuple(args.rules.split(","))), args.word, args.steps,
                          args.backend, clip=not args.full)
    print("backend", used, "initial", "full" if args.full else "verified suffix")
    for event in events:
        print(event)
