"""Read the original Queue rows via westward 01 collisions.

A single-ray word releases an auxiliary one-way message. It travels
only through the physical 01 strip. Sparse local state at collisions
reads the input and hands off to the first power-of-two contact.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Source:
    rail: int
    eye: int
    period: int
    pattern: int


@lru_cache(maxsize=64)
def source(payload):
    """Program-specific one-ray trigger, independent of the input."""
    q = Board(0, payload)
    rail = -q.distance()
    offset = (-2-rail)//2
    for eye in (rail+1, rail+2):
        x = evolve(int(q.header[::-1], 2) << -eye, offset+1)
        raw = []
        for _ in range(q.P):
            raw.append(str(x & 1))
            x ^= (x >> 1) | (x >> 2)
        if raw[:q.P//2] != raw[q.P//2:]:
            return Source(rail, eye, q.P, int("".join(raw), 2))
    raise AssertionError("no primitive carrier")


class Matcher:
    """Shift register with a startup sentinel, no clock."""

    def __init__(self, unit):
        self.full = 1 << unit.period
        self.mask = self.full-1
        self.target = unit.pattern | self.full
        self.history = 1

    def feed(self, bit):
        self.history = ((self.history & self.mask) << 1) | bit | (self.history & self.full)
        return self.history == self.target


@dataclass
class Message:
    command: object = None
    tint: int = 0
    payload: object = None


class Relay:
    """Only historical collision sites keep a relay."""

    def __init__(self):
        self.mode = "rest"
        self.left = 0

    def visit(self, hit, msg):
        if hit and msg.command is not None:
            if self.mode != "rest":
                raise AssertionError("overlapping activations")
            if msg.command == "scan":
                self.mode = "learn"
                return "start"
            if msg.command == "power":
                return "power"
            raise ValueError(msg.command)
        if self.mode == "learn":
            value = ("1", "0", "end")[msg.tint]
            if value == "0":
                self.mode, self.left = "count", 4
            else:
                self.mode = "rest"
                msg.command = "power" if value == "end" else "scan"
            return value
        if self.mode == "count":
            self.left -= 1
            if not self.left:
                self.mode = "rest"
                msg.command = "scan"
                return "forward"
        return None


@dataclass(frozen=True)
class Event:
    tick: int
    ray: int
    bit: int
    action: str
    tint: int


class Trial:
    """Tick-by-tick replay. The active list represents moving messages.

    Visited rays keep local state. All other sites forward messages until
    the next contact. Absolute coordinates and the audit log belong to
    the simulator. Relay.visit receives neither.
    """
    initial = "scan"
    relay = Relay

    def __init__(self, row, payload):
        self.row, self.payload = row, payload
        self.sender = source(payload)
        self.eye = Matcher(self.sender)
        self.upper = len(payload)+2
        if row.right != "0" or row.start+len(row.data) > self.upper:
            raise ValueError("need Queue's finite patch and zero right tail")
        self.tick = 0
        self._cover(self.sender.rail-63)
        self.unused = True
        self.active = {}
        self.cells = {}
        self.events = []
        self.emissions = []
        self.collisions = []
        self.finished = False
        self.eyes = bytearray()

    def _cover(self, left):
        self.bottom = left
        seed = int(cone(self.row, left, self.upper)[::-1], 2)
        self.bits = evolve(seed, self.tick)

    def bit(self, ray):
        if ray < self.bottom:
            self._cover(ray-63)
        return (self.bits >> (ray-self.bottom)) & 1

    def log(self, event):
        self.events.append(event)
        if event.action == "power":
            self.finished = True

    def process(self, ray, msg, release):
        bit = self.bit(ray)
        hit = bit == (ray & 1)
        old = ray in self.cells
        if hit:
            self.collisions.append((release, ray, self.tick))
            if not old:
                self.cells[ray] = self.relay()
        if old or hit:
            notice = self.cells[ray].visit(hit, msg)
            if notice is not None:
                self.log(Event(self.tick, ray, bit, notice, msg.tint))
            if old:
                msg.tint = (msg.tint+1) % 3
        return hit

    def step(self):
        active = {}
        for ray, (msg, release) in self.active.items():
            if self.process(ray, msg, release):
                continue
            if not ray & 1:
                # The adjacent odd ray sees the result on this same tick.
                ray -= 1
                if self.process(ray, msg, release):
                    continue
            active[ray-1] = msg, release
        bit = self.bit(self.sender.eye)
        self.eyes.append(bit)
        if self.eye.feed(bit):
            command = self.initial if self.unused else None
            self.unused = False
            self.emissions.append(self.tick+1)
            active[self.sender.rail] = Message(command), self.tick+1
        self.active = active
        self.bits ^= (self.bits >> 1) | (self.bits >> 2)
        self.tick += 1

    def play(self):
        while not self.finished:
            self.step()
        return self


def path(trial):
    """Original ray samples, losslessly represented by first departure."""
    start = trial.sender.rail
    for release, last, tick in trial.collisions:
        for ray in range(start, last-1, -1):
            t = release+(-ray//2)-(-start//2)
            bit = (ray & 1) ^ int(ray != last)
            yield t, t+ray, str(bit)
        if t != tick:
            raise AssertionError("contact delay")
    for waiting, (_, release) in trial.active.items():
        for ray in range(start, waiting, -1):
            t = release+(-ray//2)-(-start//2)
            yield t, t+ray, str(1-(ray & 1))


def validate(program, word, trial):
    """Coordinates, powers and tape are checks after the replay only."""
    q = Board(0, header(program))
    start = launch(0, word)
    h = (q.distance()-2)//2
    if trial.emissions != list(range(q.P+h, trial.tick+1, q.P)):
        raise AssertionError("trigger word")
    level = 3*len(word)+4
    power = 1 << level
    ends = tuple(e for e in trial.events if e.action == "power")
    if len(ends) != 1:
        raise AssertionError("terminal")
    hit = ends[0]
    delay = (-2-hit.ray)//2
    if hit.tick != (power-start)*q.P+delay or hit.ray != -q.distance(level):
        raise AssertionError("terminal timing")
    reads = [e.action for e in trial.events if e.action in ("1", "0", "end")]
    if reads != [*word, "0", "end"]:
        raise AssertionError(("decoded", reads))
    if len(trial.cells) > (start+len(trial.emissions)).bit_length():
        raise AssertionError("too many auxiliary relays")

def verify(trial, backend="auto"):
    """Independent native replay of every collision and passage sample.

    The trigger eye is checked for a full period and the entire right
    suffix containing it is checked at both ends. Determinism then
    allows comparison of every observed eye sample to this period.
    """
    s = trial.sender
    eye = trial.eyes[:s.period]
    if eye * (len(trial.eyes)//s.period) + eye[:len(trial.eyes) % s.period] != trial.eyes:
        raise AssertionError("eye not repeating")
    upper = cone(trial.row, s.eye, trial.upper)
    tests = [(0, s.eye, upper), (s.period, s.period+s.eye, upper)]
    tests.extend((t, s.eye+t, str(bit)) for t, bit in enumerate(eye))
    tests.extend(path(trial))
    tests.sort()
    name, rows = sample(trial.row, [(t, i, len(word)) for t, i, word in tests], backend)
    for test, raw in zip(tests, rows, strict=True):
        if test[2] != raw:
            raise AssertionError((test, raw))
    return name, len(tests)-2-s.period


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0")
    parser.add_argument("--word", default="10")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    run = Trial(encode(p, args.word, args.backend), header(p)).play()
    validate(p, args.word, run)
    print("sender", run.sender)
    for e in run.events:
        print(e)
    print(len(run.collisions), "collisions,", len(run.cells), "visited sites")
    if args.verify:
        backend, n = verify(run, args.backend)
        print(backend, "checked", n, "strip cells and the trigger")


if __name__ == "__main__":
    main()
