"""A read-only, distributed comparator and a stationary external controller.

The field, comparison flags, eastward latches and returning packets are
advanced one ordinary tick at a time. The controller receives only a
startup bit and subsequent packet arrivals. No tap, queue width, body,
input word or absolute tick is available to its transition function.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.beacon.queue_dial_beacon import Marker, seed
from research.queue_dial.tint.queue_dial_tint import rotate


class Relay:
    """Moving bit j is ordinary site t-j. Even j holds the pair's right side."""

    def __init__(self):
        self.mask = self.seen = self.found = self.past = 0
        self.one = self.two = self.a = self.b = 0

    def advance(self, bits):
        # Each even nonnegative initial site launches a comparison.
        # Until reaching site t all earlier tested sites were blank.
        self.mask = (self.mask << 2) | 1
        seen, found = self.seen << 2, self.found << 2
        right, left = bits & self.mask, (bits >> 1) & self.mask
        # A leading one starts the check. On subsequent sides the
        # reference is one on the right and zero on the left.
        r = seen & ~found & ~right
        seen |= right
        l = seen & ~(found | r) & left
        self.seen = seen | left
        self.found = found | r | l

        # West-going information moves two ray indices per tick.
        # A stored flash stays on its east-going ray.
        a, b = self.a << 2, self.b << 2
        c, d = rotate(a, b, self.past & self.mask)
        self.a, self.b = rotate(c, d, (self.past >> 1) & self.mask)
        self.one = (self.one << 2) | (r & a) | (l & c)
        self.two = (self.two << 2) | (r & b) | (l & d)
        self.past |= r | (l << 1)

    def packet(self, index):
        if not self.found & (1 << index):
            return None
        return ((self.one >> index) & 1) + 2*((self.two >> index) & 1)


class Scout:
    """A half-speed outbound reader and a full-speed return channel."""

    def __init__(self):
        self.distance = self.phase = 0
        self.messages = [0]*4  # blank, zero, one, two

    def advance(self, relay, origin):
        self.messages = [bits >> 1 for bits in self.messages]
        if self.phase == 0:
            value = relay.packet(origin+self.distance)
            self.messages[0 if value is None else value+1] |= 1 << self.distance
        self.phase = (self.phase+1) % 4
        self.distance += self.phase % 2 == 0
        for i, messages in enumerate(self.messages):
            if messages & 1:
                return True, None if i == 0 else i-1
        return False, None


class Startup:
    """A 1/7 marker chased at speed 1/6 after the trigger."""

    def __init__(self):
        self.position = self.phase = self.chase = self.six = 0
        self.chasing = self.placed = False

    def trigger(self):
        self.chasing = True
        self.placed = self.position == 0

    def ordinary(self):
        if self.placed:
            return
        self.position += self.phase == 0
        self.phase = (self.phase+1) % 7
        if self.chasing:
            self.six = (self.six+1) % 6
            self.chase += self.six == 0
            self.placed = self.chase == self.position

    def advance(self):
        # This marker moves on ordinary ticks, including between packets.
        pass


class Sweep:
    """One finite number of round trips and a concurrent replacement marker."""

    def __init__(self, count, gait):
        self.count = count
        self.builder = Marker(gait)
        self.out = True
        self.position = 0

    def advance(self, wall):
        self.builder.advance()
        self.position += 1 if self.out else -1
        if wall.placed and self.position == wall.position:
            self.out = False
        if self.position:
            return False
        self.count -= 1
        self.out = True
        if self.count:
            return False
        self.builder.launch()
        return True


class Controller:
    """Finite local flags, two reflector lanes and the current sweep."""

    def __init__(self, program, startup):
        self.rules = program.rules
        self.phase = 0
        self.rear = startup
        self.front = Marker("0", position=1, chase=0)
        self.remaining = 4
        self.sweep = None
        self.popping = False
        self.word = iter(())

    def receive(self, value):
        if self.remaining:
            if self.remaining < 4:
                self.front.advance()
            self.remaining -= 1
            return None

        self.front.advance()
        self.rear.advance()
        if self.sweep:
            if not self.sweep.advance(self.front if self.popping else self.rear):
                return None
            if self.popping:
                self.front = self.sweep.builder
                self.popping = False
            else:
                self.rear = self.sweep.builder
            bit = next(self.word, None)
            if bit is not None:
                self.sweep = Sweep(6, "10100") if bit == "1" else Sweep(4, "10")
                return None

        if value == 2:
            return "halt"
        if value not in (0, 1):
            raise AssertionError("blank command")
        self.word = iter(self.rules[self.phase] if value else "")
        self.phase = (self.phase+1) % len(self.rules)
        self.popping = True
        # Ceiling-speed 4/15 moves on ticks 1, 4, 8, 12 of each group.
        self.sweep = Sweep(11, "100100010001000") if value else Sweep(12, "1000")
        return str(value)


@dataclass(frozen=True)
class Visit:
    tick: int
    answer: str


def observe(row, program, horizon, stride=1):
    """A finite prefix of the unedited field and its observation network."""
    if horizon < 0 or stride < 1:
        raise ValueError("expected nonnegative horizon and positive stride")
    bits = int(row.data, 2) << (1-row.start-len(row.data))
    relay = Relay()
    starter = Startup()
    scout = controller = crossing = None
    visits, history = [], {}
    left = row.start
    for t in range(horizon+1):
        if t:
            bits ^= (bits << 1) | (bits << 2)
            starter.ordinary()
        if t % stride == 0:
            history[t] = bits
        relay.advance(bits)
        if scout is None and (bits >> t) & 1:
            crossing = t
            starter.trigger()
            scout = Scout()
            controller = Controller(program, starter)
        if scout is not None:
            arrived, packet = scout.advance(relay, t)
            if arrived:
                answer = controller.receive(packet)
                if answer is not None:
                    visits.append(Visit(t, answer))
                    if answer == "halt":
                        break
    history[t] = bits
    windows = [(u, left-u, 2*u-left+1) for u in history]
    return crossing, visits, windows, list(history.values())


def replay(program, w, horizon, backend="auto", stride=1):
    """Separate physical check and direct interpreter certification."""
    row = seed(w)
    crossing, visits, windows, history = observe(row, program, horizon, stride)
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != history:
        raise AssertionError("native and packed rows disagree")
    d = 8**len(w)//2
    if crossing != (d if d <= horizon else None):
        raise AssertionError("trigger disagrees")
    expected = []
    for n, (_, x) in enumerate(program.states(w, len(visits))):
        time = d+6*((body(x)+4)*8**n-body(w))
        if time > horizon:
            break
        expected.append(Visit(time, x[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, crossing, visits, len(history)


if __name__ == "__main__":
    for rules, w, horizon, stride in [(("",), "", 24, 1), (("0",), "1", 1600, 1),
                                     (("01", "", ""), "1", 12500, 127)]:
        print(rules, w, replay(Program(rules), w, horizon, stride=stride))
