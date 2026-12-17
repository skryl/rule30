"""External local-particle timer driven by the edge of an unmodified Rule 30 orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import binary
from research.track.needle.track_needle import EXE, Event, observe, prepare
from research.track.singleton.track_singleton import body


class Field:
    """Sparse simulation of a separate one-dimensional signal medium.

    A channel occupies at most one site. It moves at most once per tick.
    At a site all nonreacting channels pass through one another.
    """

    def __init__(self):
        self.particles = {}

    def emit(self, name, erase=False):
        assert name not in self.particles
        self.particles[name] = (0, 0, erase)

    def step(self):
        """Report only arrivals of the return channel at site zero."""
        cells = {}
        for name, (x, phase, erase) in self.particles.items():
            if name == "half":
                x += phase == 0
                phase = 1-phase
            elif name == "third":
                x += phase == 2
                phase = (phase+1) % 3
            elif name in ("pursuer", "out"):
                x += 1
            elif name == "back":
                x -= 1
            else:
                assert name == "mirror"
            cells.setdefault(x, {})[name] = phase, erase
        self.particles = {}
        arrived = False
        for x, here in cells.items():
            if "half" in here and "pursuer" in here:
                del here["half"], here["pursuer"]
                here["mirror"] = (0, False)
            for name in ("third", "out"):
                if "mirror" in here and name in here:
                    _, erase = here.pop(name)
                    if erase:
                        del here["mirror"]
                    here["back"] = (0, False)
            if x == 0 and "back" in here:
                del here["back"]
                arrived = True
            for name, (phase, erase) in here.items():
                assert name not in self.particles
                self.particles[name] = (x, phase, erase)
        return arrived


class Reader:
    """The origin sees the edge position and a single return port."""

    def __init__(self, rules):
        self.rules = tuple(body(binary(v))//2-2 if v else None for v in rules)
        if not self.rules:
            raise ValueError("need at least one cyclic rule")
        self.phase = self.count = self.armed = self.left = self.low = 0
        self.mark = self.first = None
        self.stopped = self.first_pulse = False
        self.field = Field()

    def arm(self):
        if self.armed < 2:
            self.field.emit(("half", "pursuer")[self.armed])
            self.armed += 1

    def feed(self, pos):
        if self.stopped:
            return Event()
        pulse = pos < self.low
        self.low = min(self.low, pos)
        if self.mark is None:
            self.mark = pos
            return Event(pulse)
        if self.field.step():
            assert self.count == 3 and self.armed == 2
            if self.left:
                self.left -= 1
                self.field.emit("out", self.left == 0)
                return Event(pulse)
            self.count = self.armed = 0
            return Event(pulse, completed=True)
        if self.count == 3:
            if pulse:
                self.arm()
            return Event(pulse)
        if pos > self.mark:
            return Event(pulse)
        self.count += 1
        rule = self.rules[self.phase]
        if self.count == 1:
            self.first = pos
            self.first_pulse = pulse
            if pulse and rule is not None:
                self.arm()
            return Event(pulse)
        if self.count == 2:
            return Event(pulse)
        bit = int(self.first < pos)
        self.mark = min(self.first, pos)
        self.phase = (self.phase+1) % len(self.rules)
        if bit and rule is not None:
            self.left = rule
            self.field.emit("third", self.left == 0)
            if pulse:
                self.arm()
            return Event(pulse, bit)
        assert self.armed == 0
        self.count = 0
        self.stopped = self.first_pulse if bit else pulse
        return Event(pulse, bit, True, self.stopped)


class Report(NamedTuple):
    backend: str
    heads: list
    mirrors: list
    completions: list
    halt: int | None


def replay(tape, rules, until, backend="auto"):
    """Independent checks of the physical input and the separate signal field."""
    controller = Reader(rules)
    engine, positions = observe(prepare(tape, backend), until, backend)
    age = body(tape)+1
    heads, mirrors, completions = [], [], []
    halt = None
    previous = False
    for tick, pos in enumerate(positions):
        evt = controller.feed(pos)
        field = controller.field.particles
        if "mirror" in field and not previous:
            x, _, _ = field["mirror"]
            assert age+tick == 3*x
            mirrors.append((tick, x))
        previous = "mirror" in field
        if evt.head is not None:
            k = len(heads)
            assert evt.head == int(tape[0])
            assert age+tick == (body(tape)+4) << (3*k)
            heads.append((tick, evt.head))
            tape = tape[1:]+(rules[k % len(rules)] if evt.head else "")
        if evt.completed:
            k = len(completions)
            _, bit = heads[k]
            expected = ((body(tape)+1) << (3*(k+1))) + (2*bit << (3*k))
            assert age+tick == expected and evt.halt == (not tape)
            assert not field
            completions.append(tick)
        if evt.halt:
            halt = tick
            break
    return Report(engine, heads, mirrors, completions, halt)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=33000)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
