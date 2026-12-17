"""A one-way Queue reader with three external timers and a single moving site.

The initial rear scale uses a single dyadic measurement. All instructions
then use relative waits and physical samples. The independent verifier can
replay the original physical dates, which grow rapidly with the step.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import evolve, period
from research.forward.slice.forward_slice import decode
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


def magnitude(row):
    """Only the enclosing power of two enters the controller."""
    first = row.data.find("1")
    width = -row.start-first-2
    if first < 0 or width < 2 or row.left != "0":
        raise ValueError("Missing Queue left edge")
    return 1 << ((width-1).bit_length()-1)


@dataclass(frozen=True)
class Clock:
    phase: int
    front: int
    rear: int
    wall: int

    def move(self, size, amount):
        return Clock((self.phase+1) % size, 8*self.front,
                     self.rear << (3*(amount.bit_length()//3)), 64*self.wall)

    def wait(self, bit, amount):
        return 46*self.wall+(6 if bit else 8)*self.front+amount*self.rear


class Sensor:
    """Simulate the physical scene in the proof's moving coordinates.

    A visited ray has period dividing the supplied duration. Reducing the
    simulation time is optional. Raw physical times stay in the replay log.
    """

    def __init__(self, row, edge, reduce=True):
        if row.right != "0" or row.start+len(row.data) > edge+1:
            raise ValueError("Need the original blank right exterior")
        self.row = row
        self.edge = self.ray = edge
        self.tick = 0
        self.reduce = reduce
        self.log = []
        self.t0 = self.bits = self.bottom = None

    def wait(self, length, shift=False):
        if length < int(shift):
            raise ValueError("Insufficient time for a pause")
        self.tick += length
        self.ray -= int(shift)

    def bit(self, cycle):
        if self.reduce:
            seed = int(cone(self.row, self.ray, self.edge+1)[::-1], 2)
            bit = evolve(seed, self.tick % cycle) & 1
        else:
            if self.bottom is None or self.ray < self.bottom:
                self.bottom = self.ray-63
                self.bits = int(cone(self.row, self.bottom, self.edge+1)[::-1], 2)
                self.t0 = 0
            self.bits = evolve(self.bits, self.tick-self.t0)
            self.t0 = self.tick
            bit = self.bits >> (self.ray-self.bottom) & 1
        self.log.append((self.tick, self.tick+self.ray, bit))
        return bit


def setup(sensor, size, d, v):
    """One physical bit on each upper program ray."""
    if size < 1 or d < 1 or d % size or v < 1 or v & (v-1):
        raise ValueError("Need a rectangular header and a dyadic rear scale")
    p = 16*period(d)
    delay = 2*period(d)-1
    payload = []
    for k in range(d):
        sensor.wait(p+(delay if k == 0 else 0), shift=True)
        payload.append(str(sensor.bit(p)))
    bits = "".join(reversed(payload))
    n = d//size
    table = [2*int(bits[i:i+n][::-1], 2) for i in range(0, d, n)]
    sensor.wait(2*p*p+p-(d*p+delay), shift=True)
    return table, Clock(0, p, v, p*p)


def visit(sensor, interval, duration):
    """Latch the first unequal pair, then hold until the wall signal."""
    cycle = 2*interval
    while duration:
        first = sensor.bit(cycle)
        sensor.wait(interval)
        second = sensor.bit(cycle)
        sensor.wait(interval, shift=True)
        duration -= cycle
        if first != second:
            sensor.wait(duration)
            return first
        if duration < cycle:
            break
    raise ValueError("No valid contact before the wall")


def control(sensor, table, clock, bound):
    """No step number, absolute time or position enters a decision."""
    for _ in range(bound):
        a = visit(sensor, 2*clock.front, 16*clock.wall)
        sensor.wait(2*clock.front)
        b = visit(sensor, 4*clock.front, 64*clock.wall)
        value = decode(a, b)
        yield clock, (a, b), value
        if value is None:
            return
        amount = table[clock.phase] if value else 0
        sensor.wait(clock.wait(value, amount))
        clock = clock.move(len(table), amount)


@dataclass(frozen=True)
class Event:
    clock: Clock
    pair: tuple[int, int]
    value: int | None
    hits: tuple[tuple[int, int, int], tuple[int, int, int]]
    close: int

    def reports(self, mark):
        if mark is None:
            return self.value is None
        return self.clock.phase == mark and self.value == 1


def observe(row, size, d, bound, reduce=True):
    """Timing and contact coordinates in Event are for validation only."""
    if bound < 1:
        raise ValueError("Choose a positive replay length")
    sensor = Sensor(row, d+1, reduce)
    table, clock = setup(sensor, size, d, magnitude(row))
    start = len(sensor.log)
    events = []
    for clock, pair, bit in control(sensor, table, clock, bound):
        log = sensor.log[start:]
        hits = tuple(a for a, b in zip(log[::2], log[1::2]) if a[2] != b[2])
        if tuple(hit[2] for hit in hits) != pair:
            raise AssertionError(("contacts", log))
        events.append(Event(clock, pair, bit, hits, sensor.tick))
        start = len(sensor.log)
    return sensor, events


def validate(program, word, events):
    """Check the source and the true launch clock separately."""
    p = 16*period(len(header(program)))
    states = program.states(word, len(events))
    for j, event in enumerate(events):
        phase, tape = next(states)
        u = p << (3*j)
        v = u << (3*len(tape))
        bit = int(tape[0]) if tape else None
        if event.clock != Clock(phase, u, v, u*u) or event.value != bit:
            raise AssertionError(("source", j, tape, event))
        true_time = p*(launch(3*j, tape)-launch(0, word))
        if event.close != true_time+82*u*u+3*u:
            raise AssertionError(("clock", true_time, event))
        for (t, x, raw), multiplier in zip(event.hits, (1, 3), strict=True):
            original = true_time+multiplier*u
            yield original, original+x-t, raw


def verify(program, word, sensor, events, backend="auto"):
    """Replay every literal observation and both original pop counterparts."""
    probes = sorted(sensor.log+list(validate(program, word, events)))
    used, bits = sample(sensor.row, ((t, x, 1) for t, x, _ in probes), backend)
    for measurement, raw in zip(probes, bits, strict=True):
        if measurement[2] != int(raw):
            raise AssertionError(("orbit", measurement, raw))
    return used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=2)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true", help="Replay the full physical times")
    parser.add_argument("--direct", action="store_true", help="Disable period reduction")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(p.rules):
        parser.error("Mark outside program")
    row = encode(p, args.word, args.backend)
    sensor, events = observe(row, len(p.rules), len(header(p)), args.events, not args.direct)
    list(validate(p, args.word, events))
    for i, record in enumerate(events):
        print(i, record)
    print("raw samples", len(sensor.log), "reported", any(e.reports(args.mark) for e in events))
    if args.verify:
        print("full raw replay", verify(p, args.word, sensor, events, args.backend))


if __name__ == "__main__":
    main()
