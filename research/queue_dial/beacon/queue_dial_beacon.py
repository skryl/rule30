"""A stationary startup signal on a finite Rule 30 seed.

The external observer has random spatial access to requested moving
taps and an unbounded front gauge. A separate signal lane models
rear timing by motion and reflection. No stage edits the Rule 30 row.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.queue_dial.pin.queue_dial_pin import distance, seed as pin_seed, strip


def seed(word):
    """The compiler is the only source of the word and its length."""
    delay = 8**len(word)//2
    preparation = body(word)-delay
    return Row(bin(strip(preparation, 2*preparation+1))[2:], -2*preparation-delay)


class Field:
    def __init__(self, row):
        self.bits = int(row.data, 2)
        self.right = row.start+len(row.data)-1
        self.tick = 0
        self.readings = []

    def read(self, site):
        i = self.right-site
        bit = int(i >= 0 and (self.bits >> i) & 1)
        self.readings.append((self.tick, site, bit))
        return bit

    def advance(self):
        self.bits ^= (self.bits << 1) | (self.bits << 2)
        self.right += 1
        self.tick += 1


@dataclass
class Marker:
    """An external marker, followed later by a unit-speed chaser."""
    gait: str
    phase: int = 0
    position: int = 0
    chase: int | None = None
    placed: bool = False

    def launch(self):
        self.chase = 0
        self.placed = self.position == 0

    def advance(self):
        if self.placed:
            return
        self.position += self.gait[self.phase] == "1"
        self.phase = (self.phase+1) % len(self.gait)
        if self.chase is not None:
            self.chase += 1
            self.placed = self.chase == self.position


@dataclass(frozen=True)
class Visit:
    tick: int
    pair: tuple[int, int]
    sites: tuple[int, int]

    @property
    def head(self):
        return "1" if self.pair[0] else None if self.pair[1] else "0"


def lap(clock, wall, new):
    """Advance all signals until a pulse has hit and returned."""
    outgoing = True
    x = 0
    while outgoing or x:
        clock.advance()
        new.advance()
        wall.advance()
        x += 1 if outgoing else -1
        if outgoing and wall.placed and x == wall.position:
            outgoing = False


def observe(field, program, commands):
    """Run on a valid installed row. Only the first site-zero high starts execution."""
    wall = Marker("10")
    while not field.read(0):
        field.advance()
        wall.advance()
    wall.launch()
    crossing = field.tick
    log = []
    for _ in range(4):
        field.advance()
        wall.advance()
    front = 1
    for n in range(commands):
        elapsed = field.tick-crossing
        sites = (elapsed-distance(3*n+1), elapsed-distance(3*n+2))
        visit = Visit(field.tick, tuple(field.read(i) for i in sites), sites)
        log.append(visit)
        if visit.head is None or n+1 == commands:
            break
        for _ in range(front*(22 if visit.head == "1" else 24)):
            field.advance()
            wall.advance()
        front *= 8
        if visit.head == "1":
            for b in program.rules[n % len(program.rules)]:
                new = Marker("10100" if b == "1" else "10")
                for _ in range(6 if b == "1" else 4):
                    lap(field, wall, new)
                new.launch()
                wall = new
    return crossing, log


def replay(program, word, commands, backend="auto"):
    """Native checks of every requested bit and a separate logical chronology."""
    if commands <= 0:
        raise ValueError("expected a positive command bound")
    row = seed(word)
    field = Field(row)
    crossing, log = observe(field, program, commands)
    target = pin_seed(word)
    windows = [(t, x, 1) for t, x, _ in field.readings]
    expected = [str(bit) for _, _, bit in field.readings]
    windows.insert(crossing+1, (crossing, target.start, len(target.data)))
    expected.insert(crossing+1, target.data)
    mode, raw = sample(row, windows, backend)
    if raw != expected:
        raise AssertionError("ordinary orbit or startup row disagrees")
    if 2*crossing != (8**len(word) if word else 0):
        raise AssertionError("startup time disagrees")
    states = program.states(word, commands-1)
    for n, (visit, (_, v)) in enumerate(zip(log, states, strict=True)):
        if visit.head != (v[:1] or None):
            raise AssertionError("raw bits disagree with the queue")
        if body(word)+visit.tick-crossing != 8**n*(body(v)+4):
            raise AssertionError("command timing disagrees")
    return mode, crossing, log


if __name__ == "__main__":
    for rules, word, n in [(("",), "", 1), (("0",), "1", 3), (("01", "", ""), "1", 4)]:
        mode, crossing, visits = replay(Program(rules), word, n)
        print(mode, rules, word, crossing, [(v.tick, v.pair) for v in visits])
