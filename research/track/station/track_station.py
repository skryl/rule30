"""External finite-state stations driven by ordered Rule 30 pair sweeps."""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.needle.track_needle import Event, edge, prepare
from research.track.pointer.track_pointer import Field
from research.track.ray.track_ray import observe
from research.track.singleton.track_singleton import body


def prime(size, backend="auto"):
    """Preinstall exactly the stations reached before the input's age."""
    if size < 1:
        raise ValueError("empty input")
    ages = [1 << i for i in range(3*size)]
    width = 32
    while True:
        windows = [(t, t+1-width, width) for t in ages]
        _, data = sample(Row("11", -1), windows, backend)
        found = [edge(w, 1-width) for w in data]
        if None not in found:
            return {-p for p in found}
        width *= 2


@dataclass
class Site:
    known: bool = False
    front: bool = False
    low: bool = False


class Reader:
    """The moving marker is one bit at one station. No saved positions."""

    def __init__(self, rules, marks):
        self.rules = tuple(body(binary(v))//2-2 if v else None for v in rules)
        if not self.rules or 1 not in marks:
            raise ValueError("need a nonempty rule table and an initial station")
        self.sites = {i: Site(True, i == 1) for i in marks}
        self.phase = self.armed = 0
        self.stopped = False
        self.boot = True
        self.left = None
        self.field = Field()

    def feed(self, wave):
        """A wave supplies its live ones followed by the first zero."""
        if self.stopped:
            return Event()
        enabled = self.left is None and not self.boot
        self.boot = False
        advance = choose = False
        head = None
        for i, bit in enumerate(wave):
            site = self.sites.setdefault(i, Site())
            if enabled:
                if site.front:
                    site.front = False
                    choose = True
                elif site.low:
                    site.low = False
                    advance = True
                elif choose and site.known:
                    head = int(bit)
                    choose = False
                    advance = bool(bit)
                    site.low = not bit
            if not bit:
                assert not choose
                pulse = not site.known
                site.known = True
                if advance:
                    site.front = True
                break
        else:
            raise ValueError("incomplete sweep")

        if self.field.step():
            assert self.left is not None and self.armed == 2
            if self.left:
                self.left -= 1
                self.field.emit("out", self.left == 0)
                return Event(pulse)
            self.left = None
            self.armed = 0
            return Event(pulse, completed=True)
        if advance:
            rule = self.rules[self.phase] if head else None
            self.phase = (self.phase+1) % len(self.rules)
            if rule is None:
                self.stopped = pulse
                return Event(pulse, head, True, pulse)
            self.left = rule
            self.field.emit("third", self.left == 0)
        if self.left is not None and self.armed < 2 and pulse:
            self.field.emit(("half", "pursuer")[self.armed])
            self.armed += 1
        return Event(pulse, head)


class Report(NamedTuple):
    backend: str
    heads: list
    completions: list
    discoveries: list
    halt: int | None
    available: int | None


def replay(tape, rules, until, backend="auto"):
    n = len(tape)
    marked = prime(n, backend)
    trace = observe(prepare(tape, backend), until, backend)
    reader = Reader(rules, marked)
    age = body(tape)+1
    heads, completions, discoveries = [], [], []
    halt = available = None
    for t, scan in enumerate(trace.scans):
        wave = (trace.rows[t+i//2][i] == "1" for i in range(scan.depth+1))
        event = reader.feed(wave)
        assert event.pulse == ((age+t) & (age+t-1) == 0)
        if event.head is not None:
            k = len(heads)
            f = 1 << (3*k)
            assert age+t == f*(body(tape)+2)
            assert event.head == int(tape[0])
            heads.append((t, event.head))
            if k >= n:
                prior = 2*f-age
                site = trace.scans[prior].depth
                assert site not in marked and prior+site//2 < t-f
                assert int(trace.rows[t+site//2][site]) == event.head
                discoveries.append((k, site, prior, prior+site//2))
            tape = tape[1:]+(rules[k % len(rules)] if event.head else "")
        if event.completed:
            k = len(completions)
            assert age+t == (body(tape)+1) << (3*(k+1))
            assert not reader.field.particles and event.halt == (not tape)
            completions.append(t)
        if event.halt:
            halt, available = t, scan.available
            break
    return Report(trace.backend, heads, completions, discoveries, halt, available)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=33000)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
