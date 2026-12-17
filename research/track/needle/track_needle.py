"""Observe the rightmost departure from 11 on a Rule 30 orbit.

The streaming reader receives only one edge position at a time. Tick
numbers, the direct cyclic tag simulation and the initial age belong
to the test harness. They are never sent to the reader.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.singleton.track_singleton import body


def edge(word, start):
    """First departure westward from the pair at the eastern end."""
    i = word.rfind("1")
    if i <= 0:
        return None
    if word[i-1] == "0":
        return start+i-1
    j = word.rfind("1", 0, i-1)
    return start+j if j >= 0 else None


def prepare(tape, backend="auto"):
    n = len(binary(tape))
    if not n:
        raise ValueError("need a nonempty raw binary tape")
    half = 1 << (3*n-1)
    age = body(tape)+1
    times = (half, age)
    _, (old, row) = sample(Row("11", -1), [(t, -1-t, 2*t+2) for t in times], backend)
    previous = edge(old, -1-2*half)
    assert previous is not None
    return Row(row, -1-2*age-previous)


def observe(row, until, backend="auto", width=64):
    """Sample a sufficient moving band. Widen if a departure is missing."""
    if width < 2 or until < 0:
        raise ValueError("need at least two cells and a nonnegative horizon")
    while True:
        start = row.start+len(row.data)-width
        engine, raw = sample(row, [(i, i+start, width) for i in range(until+1)], backend)
        values = [edge(w, start) for w in raw]
        if None not in values:
            return engine, values
        width *= 2


@dataclass
class Cursor:
    bits: int
    started: bool
    position: int = 0

    def feed(self, pulse):
        self.position += -1 if self.started and self.bits & 1 else 1
        if pulse:
            if self.started:
                self.bits >>= 1
            self.started = True
        return self.bits == 0 and self.position == 0


class Event(NamedTuple):
    pulse: bool = False
    head: int | None = None
    completed: bool = False
    halt: bool = False


class Reader:
    """A streaming external observer with no timestamp or command count."""

    def __init__(self, rules):
        self.rules = tuple(body(binary(v)) // 2 for v in rules)
        if not self.rules:
            raise ValueError("need at least one cyclic rule")
        self.phase = self.low = self.count = 0
        self.mark = self.first = self.cursor = None
        self.stopped = self.first_pulse = False

    def feed(self, pos):
        if self.stopped:
            return Event()
        pulse = pos < self.low
        self.low = min(self.low, pos)
        if self.mark is None:
            self.mark = pos
            return Event(pulse)
        if self.cursor and self.cursor.feed(pulse):
            assert self.count == 3
            self.cursor = None
            self.count = 0
            return Event(pulse, completed=True)
        if self.count == 3 or pos > self.mark:
            return Event(pulse)
        self.count += 1
        if self.count == 1:
            self.first = pos
            self.first_pulse = pulse
            rule = self.rules[self.phase]
            self.cursor = Cursor(rule, pulse) if rule else None
            return Event(pulse)
        if self.count == 2:
            return Event(pulse)
        bit = int(self.first < pos)
        self.mark = min(self.first, pos)
        self.phase = (self.phase+1) % len(self.rules)
        if bit and self.cursor:
            return Event(pulse, bit)
        self.cursor = None
        self.count = 0
        self.stopped = self.first_pulse if bit else pulse
        return Event(pulse, bit, True, self.stopped)


class Report(NamedTuple):
    backend: str
    records: list
    heads: list
    completions: list
    halt: int | None


def replay(tape, rules, until, backend="auto"):
    """Read actual rows and cross-check against a separate direct execution."""
    reader = Reader(rules)
    row = prepare(tape, backend)
    engine, positions = observe(row, until, backend)
    initial = body(tape)+1
    records, heads, completions = [], [], []
    halt = None
    for t, pos in enumerate(positions):
        event = reader.feed(pos)
        if event.pulse:
            records.append(t)
            assert (initial+t) & (initial+t-1) == 0
        if event.head is not None:
            k = len(heads)
            assert event.head == int(tape[0])
            f = 1 << (3*k)
            assert initial+t == (body(tape)+4)*f
            heads.append((t, event.head))
            tape = tape[1:]+(rules[k % len(rules)] if event.head else "")
        if event.completed:
            k = len(completions)
            first = heads[k][0]
            target = ((body(tape)+1) << (3*(k+1)))-initial
            assert t == max(first, target) and event.halt == (not tape)
            completions.append(t)
        if event.halt:
            halt = t
            break
    return Report(engine, records, heads, completions, halt)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=33000)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
