"""Read the original Queue by paired scans and head coincidences.

The interpreter keeps finitely many read-only head positions on one
space-time diagram. Those positions can be arbitrarily far apart. No
tap table, old data band, program supplied by the caller or source-side
tape enters its decisions. The diagram cache and replay log are for the
simulator, outside the interpreter.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer as Diagram
from research.compass_queue.overview.compass_queue import body, encode, header, launch
from research.compass.tally.compass_tally import period
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Head:
    """A point at physical site tick+ray on row tick."""
    tick: int = 0
    ray: int = -3

    def advance(self, stride):
        return Head(self.tick+stride, self.ray)

    def left(self):
        return Head(self.tick, self.ray-1)


@dataclass(frozen=True)
class Reading:
    one: Head
    two: Head
    three: Head
    four: Head
    bit: str | None

    @property
    def winner(self):
        if self.bit is None:
            raise ValueError("empty reading has no survivor")
        return self.one if self.bit == "1" else self.two


@dataclass(frozen=True)
class Event:
    start: Head
    phase: int
    reading: Reading
    count: int
    anchors: tuple[Head, Head] | None
    target: Head | None


class Echo:
    """An external observer with a single-cell read interface.

    Only the table dimensions are parameters. The stride, header offsets,
    phase and copy count have bounds fixed by those dimensions.
    """

    def __init__(self, cell, size, length):
        if min(size, length) < 1 or length % size:
            raise ValueError("need a rectangular table")
        self.cell = cell
        self.size = size
        self.width = length//size
        self.stride = 16*period(length)
        self.roll = 2*period(length)-1
        self.start = Head()
        self.phase = 0

    def deeper(self, a, b):
        """Stop on the first 1 on either scan head. Ties reject."""
        while not self.cell(b):
            if self.cell(a):
                return True
            a, b = a.left(), b.left()
        return False

    def later(self, base, cursor):
        cursor = cursor.advance(self.stride)
        while not self.deeper(base, cursor):
            cursor = cursor.advance(self.stride)
        return cursor

    def read(self, base):
        a = self.later(base, base)
        b = self.later(base, a)
        c = self.later(base, b)
        d = self.later(base, c)
        bit = "1" if self.deeper(b, a) else "0" if self.deeper(d, b) else None
        return Reading(a, b, c, d, bit)

    def entry(self):
        # Finite table scan at a fixed delay from this launch.
        x = self.start.advance(self.roll)
        base = 1+self.phase*self.width
        m = 0
        for i in reversed(range(self.width)):
            m = 2*m+int(self.cell(Head(x.tick, base+i)))
        return m

    def tail(self, cursor):
        while True:
            z = self.read(cursor)
            if z.bit is None:
                return z.one, z.two
            cursor = z.winner

    def copy(self, l, r, cursor):
        """Move two heads in tandem until the first meets r."""
        while l != r:
            l = l.advance(self.stride)
            cursor = cursor.advance(self.stride)
        return cursor

    def marked(self, index):
        if not 0 <= index < self.size:
            raise ValueError("marker outside program")
        return self.phase == index and self.read(self.start).bit == "1"

    def observe(self):
        s, i = self.start, self.phase
        z = self.read(s)
        if z.bit is None:
            return Event(s, i, z, 0, None, None)
        m = self.entry() if z.bit == "1" else 0
        target = z.winner
        anchors = None
        if m:
            anchors = self.tail(target)
            for _ in range(m):
                target = self.copy(*anchors, target)
        self.start = target
        self.phase = (i+1) % self.size
        return Event(s, i, z, m, anchors, target)


def read_only(row, size, length):
    """Use only the single-cell window method of the diagram cache."""
    grid = Diagram(row, size, length)

    def inspect(head):
        return grid.window(head.tick, head.ray, head.ray+1) == "1"

    return Echo(inspect, size, length), grid


def check(program, word, events):
    """Independent source-side validation after the read heads finish."""
    stride = 16*period(len(header(program)))
    initial = launch(0, word)
    states = list(program.states(word, len(events)))
    for i, event in enumerate(events):
        phase, tape = states[i]
        j = 3*i
        bit = tape[:1] or None
        now = stride*(launch(j, tape)-initial)
        if (event.phase, event.reading.bit, event.start) != (phase, bit, Head(now)):
            raise AssertionError(("head", i, event))
        z = event.reading
        if (z.one, z.two, z.three, z.four) != tuple(
                Head(now+stride*m*(1 << j)) for m in (1, 3, 5, 7)):
            raise AssertionError(("contacts", i, event))
        v = program.rules[phase] if bit == "1" else ""
        if event.count != body(v)//2:
            raise AssertionError(("entry", i, event))
        if v:
            k = j+3*len(tape)
            anchors = tuple(Head(stride*((m << k)-initial)) for m in (2, 4))
            if event.anchors != anchors:
                raise AssertionError(("echo", i, event))
        elif event.anchors is not None:
            raise AssertionError(("unnecessary echo", i, event))
        target = Head(stride*(launch(j+3, states[i+1][1])-initial)) if tape else None
        if event.target != target:
            raise AssertionError(("next", i, event))


def replay(program, word, steps=4, backend="auto"):
    if steps < 1:
        raise ValueError("need at least one step")
    row = encode(program, word, backend)
    reader, grid = read_only(row, len(program.rules), len(header(program)))
    events = []
    for _ in range(steps):
        event = reader.observe()
        events.append(event)
        if event.target is None:
            break
    check(program, word, events)
    return grid.verify(backend), events


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="1,0", help="comma-separated binary appendants")
    ap.add_argument("--word", default="1")
    ap.add_argument("--steps", type=int, default=3)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    used, events = replay(Program(tuple(args.rules.split(","))), args.word,
                          args.steps, args.backend)
    print("Independent replay", used)
    for e in events:
        z = e.reading
        times = tuple(h.tick for h in (z.one, z.two, z.three, z.four))
        anchors = tuple(h.tick for h in e.anchors) if e.anchors else ()
        print("start", e.start.tick, "slot", e.phase, "head", z.bit or "empty",
              "contacts", times, "copies", e.count, "anchors", anchors,
              "next", e.target.tick if e.target else "stop")


if __name__ == "__main__":
    main()
