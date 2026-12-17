"""Two simultaneous pair sensors plus one moving origin flag on Queue.

The pairs use the same regular right-suffix query as forward_duet.
They share one live Rule 30 strip. There is no temporal replay in the
controller. The numerical times below are for the simulator and audit log.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import period
from research.forward.duet.forward_duet import Pair, narrow
from research.forward.duet.forward_tandem import Cursor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Event:
    slot: int
    value: int | None
    start: int
    seen: int
    finish: int

    def reports(self, mark):
        if mark is None:
            return self.value is None
        return self.slot == mark and self.value == 1


@dataclass(frozen=True)
class Contact:
    start: int
    end: int
    ray: int
    residue: int


@dataclass(frozen=True)
class Motion:
    start: int
    end: int
    speed: int
    start_x: int
    end_x: int


class Sensor(Pair):
    """An adjacent pair in the *shared* environment."""

    def __init__(self, strip):
        self.strip = strip
        self.ray = -2
        self.mode = "off"
        self.contacts = []
        self.records = []

    @property
    def tick(self):
        return self.strip.tick

    def _raw(self, ray, width):
        return self.strip._raw(ray, width)

    def begin(self):
        super().begin()
        self.phase = 0

    def moving(self):
        return self.mode in ("ready", "chase")

    def signal(self):
        if self.mode == "off":
            return None
        self.phase = (self.phase+1) % 7
        if self.moving():
            return None
        s = self.ray-int(self.mode == "left")
        if not narrow(self._raw(s, self.strip.d+2-s), self.strip.d):
            return None
        self.records.append(Contact(self.opening, self.tick, s, self.phase))
        self.mode = "off"
        return self.phase


class Trial:
    def __init__(self, row, size, d):
        if d < 1 or size < 1 or d % size:
            raise ValueError("Invalid table dimensions")
        self.strip = Cursor(row, d)
        self.front = Sensor(self.strip)
        self.rear = Sensor(self.strip)
        self.events = []
        self.bells = []
        self.motion = []
        self.table = self.strip.table(size)
        self.rear.begin()
        self.second = False
        self.steady = False
        self.x = 0

    def strobe(self, speed):
        # Followers already on their rays keep following them. The
        # coordinate x moves one unit for the first |speed| ticks per P.
        n = self.strip.p
        while n and (self.front.moving() or self.rear.moving()):
            if self.front.moving():
                self.front._sense()
            if self.rear.moving():
                self.rear._sense()
            self.strip._elapse(1)
            n -= 1
        self.strip._elapse(n)
        self.x += speed
        g = self.rear.signal()
        bell = False
        if g is not None:
            if not self.steady:
                if g == 1:
                    self.second = False
                elif g == 2 and not self.second:
                    self.second = True
                elif g == 4 and self.second:
                    self.steady = True
                else:
                    raise ValueError("Invalid rear record")
            bell = self.steady
            if bell:
                self.bells.append(self.strip.tick)
            self.rear.begin()
        return bell, self.front.signal()

    def leg(self, speed, home=False):
        start, before = self.strip.tick, self.x
        if home:
            while self.x != 0:
                self.strobe(speed)
        else:
            while not self.strobe(speed)[0]:
                pass
        self.motion.append(Motion(start, self.strip.tick, speed, before, self.x))

    def align(self):
        self.leg(16)
        self.leg(-16)
        self.leg(16, home=True)

    def write(self, bit):
        self.leg(16)
        self.leg(-10-bit)
        self.leg(0)
        self.leg(16, home=True)

    def search(self):
        self.front.begin()
        while True:
            _, signal = self.strobe(0)
            if signal is not None:
                return signal

    def read(self):
        k = self.search()
        if k == 1:
            return 1
        if k == 2:
            j = self.search()
            if j == 1:
                return 0
            if j == 4:
                return None
        raise ValueError("Invalid front record")


def observe(row, size, d, bound):
    if bound < 1:
        raise ValueError("Need a positive replay length")
    trial = Trial(row, size, d)
    trial.align()
    slot = 0
    for _ in range(bound):
        start = trial.strip.tick
        value = trial.read()
        seen = trial.strip.tick
        if value == 1:
            for bit in trial.table[slot]:
                trial.write(bit)
        trial.events.append(Event(slot, value, start, seen, trial.strip.tick))
        if value is None:
            break
        slot = (slot+1) % size
    return trial


def validate(program, word, trial):
    """Independent arithmetic checks, never used by the two sensors."""
    p = 16*period(len(header(program)))
    initial = launch(0, word)

    def date(j, tape):
        age = 16*8**(j+len(tape))+launch(3*j, tape)+8**j
        return p*(age-initial)

    for pair in (trial.rear, trial.front):
        previous = -2
        for c, r in zip(pair.contacts, pair.records):
            s = initial+r.start//p
            gap = s & -s
            if (r.start % p or r.end-r.start != gap*p or r.residue != gap % 7
                    or r.ray >= previous or c.start != r.start or c.ray-c.selected != r.ray
                    or c.arrival-r.start != (-2-previous)//2
                    or c.hit-r.start != (-2-r.ray)//2):
                raise AssertionError(("contact", r, c))
            previous = c.ray
        if len(pair.contacts) not in (len(pair.records), len(pair.records)+1):
            raise AssertionError("Unmatched search")
    expected = []
    age = 8**(len(word)+1)
    while p*(age-initial) <= trial.strip.tick:
        expected.append(p*(age-initial))
        age *= 2
    if expected != trial.bells:
        raise AssertionError(("bells", trial.bells, expected))
    for m in trial.motion:
        if (abs(m.speed) > p or m.start_x+m.speed*((m.end-m.start)//p) != m.end_x
                or m.start % p or m.end % p):
            raise AssertionError(("motion", m))
    states = program.states(word, len(trial.events))
    for j, event in enumerate(trial.events):
        slot, tape = next(states)
        start = date(j, tape)
        if tape:
            value = int(tape[0])
            output = program.rules[slot] if value else ""
            seen = date(j+1, tape[1:])
            finish = date(j+1, tape[1:]+output)
        else:
            value = None
            seen = finish = p*(24*8**j-initial)
        expected = Event(slot, value, start, seen, finish)
        if event != expected:
            raise AssertionError(("source", tape, event, expected))


def verify(program, word, trial, backend="auto"):
    """Replay every requested raw sample and contact on one direct cone."""
    validate(program, word, trial)
    probes = list(trial.strip.samples)
    for pair in (trial.rear, trial.front):
        for r in pair.records:
            probes.append((r.start, r.start+r.ray, "1"+"0"*(-3-r.ray)+"1"))
    probes.sort()
    name, bits = sample(trial.strip.row, ((t, x, len(s)) for t, x, s in probes), backend)
    for probe, raw in zip(probes, bits, strict=True):
        if probe[2] != raw:
            raise AssertionError(("orbit", probe, raw))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=4)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(program.rules):
        parser.error("Mark outside program")
    row = encode(program, args.word, args.backend)
    trial = observe(row, len(program.rules), len(header(program)), args.events)
    validate(program, args.word, trial)
    for j, event in enumerate(trial.events):
        print(j, event)
    print("bells", trial.bells)
    print("samples", len(trial.strip.samples),
          "reported", any(e.reports(args.mark) for e in trial.events))
    if args.verify:
        print("full raw replay", verify(program, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
