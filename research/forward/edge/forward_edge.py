"""A parked Queue write marker. The marker reads back each actual write.

During setup a third adjacent pair follows the first payload rank beyond the
logical end. Its local clearance pulses steer the writes. The two raw
readings on the selected ray decide when to follow the next contact.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from heapq import merge
from itertools import islice

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board
from research.forward.local.forward_local import Sensor, Trial, Bell, decode
from research.forward.local import forward_local
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Mark:
    start: int
    read: int
    finish: int
    old_ray: int
    old_bit: int
    new_bit: int
    release: int
    arrival: int
    new_ray: int


@dataclass(frozen=True)
class Port:
    start: int
    arrival: int
    ray: int
    kind: str


class Marker(Sensor):
    def __init__(self, p):
        super().__init__(p)
        self.kind = "first"
        self.count = 0
        self.request = None
        self.start = 0
        self.ports = []

    def begin(self, kind, tick):
        self.kind = kind
        self.count = 0
        self.request = None
        self.start = tick
        self.arm()

    def run(self, tick, raw):
        moving = self.side is None
        left = self.move(raw)
        if moving and not left:
            ray = -2-2*self.h-int(self.side == 1)
            self.ports.append(Port(self.start, tick, ray, self.kind))
        return left

    def bit(self, raw):
        return int(bool(raw & self.side))

    def request_input(self, value):
        early = int(self.kind == "first")
        if value is None:
            self.request = (6+early, "initial")
        else:
            self.request = (9+early-value, "input")

    def step(self, tick, raw):
        if self.signal(raw) is None:
            return None
        self.count = min(self.count+1, 19)
        if self.request and self.request[0] == self.count:
            self.begin(self.request[1], tick)
            return None
        if self.kind in ("first", "input"):
            return None
        index = self.count-{"initial": 3, "zero": 5, "one": 4}[self.kind]
        return index

    def advance(self, tick, value):
        self.begin("one" if value else "zero", tick)


class EdgeTrial(Trial):
    def __init__(self, row, size, d):
        super().__init__(row, size, d)
        self.marker = Marker(self.strip.p)
        self.edge_tail = bytearray()
        self.writes = []
        self.turns = []
        self.route = None
        # The third pair starts on the source at tick zero while
        # the first two load the program.
        other = forward_local.Cursor(row, d)
        ray = -3
        for t in range(self.strip.p):
            if ray < other.bottom:
                other._cover(ray-63)
            raw = (other.bits >> (ray-other.bottom)) & 3
            left = self.marker.run(t, raw)
            self.edge_tail.append(raw | (left << 2))
            ray -= 2*left
            other._elapse(1)
        self.first_ray = ray

    def hear(self, raw):
        if self.label is not None:
            return
        r = self.rear.signal(raw)
        if r is None:
            return
        self.rear_signals.append((self.strip.tick, self.rear.h, r))
        self.rear.arm()
        v = decode(self.rear_second, r)
        self.rear_second = v == "second"
        if not self.rear_second:
            self.marker.request_input(v)
            if v is None:
                self.mode = "align"
                self.label = "parked"
                self.bells.append(Bell("first", self.strip.tick, self.rear.h))

    def issue(self, raw):
        self.mode = "wait"
        self.saved = self.marker.bit(raw)
        self.write_start = self.strip.tick
        self.old_ray = self.marker.ports[-1].ray
        self.intention, self.pending = self.pending[0], self.pending[1:]

    def event(self, raw, edge, bound):
        tick = self.strip.tick
        home = self.site == 0 and self.fraction == 0
        if self.mode == "align" and home:
            self.open()
        elif self.mode == "home" and home:
            self.readback = self.marker.bit(edge)
            self.write_read = tick
            self.route = self.saved ^ self.readback
            self.mode = "wait2"
        elif self.mode == "home2" and home:
            port = self.marker.ports[-1]
            self.writes.append(Mark(self.write_start, self.write_read, tick,
                                    self.old_ray, self.saved, self.readback,
                                    port.start, port.arrival, port.ray))
            if self.pending:
                self.issue(edge)
            else:
                return self.close(bound)
        if self.mode != "read":
            return False
        r = self.front.signal(raw)
        if r is None:
            return False
        self.front_signals.append((tick, self.front.h, r))
        v = decode(self.front_second, r)
        if v == "second":
            self.front_second = True
            self.front.arm()
            return False
        self.value, self.seen = v, tick
        self.pending = self.table[self.slot] if v == 1 else []
        if self.pending:
            self.issue(edge)
            return False
        return self.close(bound)

    def steer(self, edge):
        j = self.marker.step(self.strip.tick, edge)
        if j is None:
            return
        previous = self.mode
        if j == 0 and self.mode == "wait":
            self.mode = "ride"
        elif j == 1 and self.mode == "ride":
            self.mode = "home"
            self.intention = None
        elif j == 5 and self.mode == "wait2":
            self.mode = "ride2"
        elif j == 6 and self.mode == "ride2":
            self.mode = "home2"
        if self.mode != previous:
            self.turns.append((self.strip.tick, j))
        if self.mode == "home2" and self.route is not None and j == 6+8*self.route:
            self.marker.advance(self.strip.tick, self.route)
            self.route = None

    def walk(self, left):
        if self.mode in ("read", "prepare", "align"):
            super().walk(left)
            return
        if self.mode == "ride":
            speed = -8-self.intention
        elif self.mode in ("wait", "home"):
            speed = 2
        elif self.mode == "ride2":
            speed = -23
        else:
            speed = 1
        displacement, self.fraction = divmod(self.fraction+speed, 128)
        self.site += displacement


def observe(row, size, d, bound):
    if bound < 1:
        raise ValueError("Need a positive replay length")
    result = EdgeTrial(row, size, d)
    strip = result.strip
    ray_f = ray_r = -3
    ray_e = result.first_ray
    while True:
        lowest = min(ray_f, ray_r, ray_e)
        if lowest < strip.bottom:
            strip._cover(lowest-63)
        f = (strip.bits >> (ray_f-strip.bottom)) & 3
        r = (strip.bits >> (ray_r-strip.bottom)) & 3
        e = (strip.bits >> (ray_e-strip.bottom)) & 3
        result.hear(r)
        result.steer(e)
        if result.event(f, e, bound):
            result.tail.append(f | (r << 2))
            result.edge_tail.append(e)
            return result
        left_r = result.label is None and result.rear.move(r)
        left_f = result.mode == "read" and result.front.move(f)
        left_e = result.marker.run(strip.tick, e)
        result.walk(left_r)
        result.tail.append(f | (r << 2) | (left_f << 4) | (left_r << 5))
        result.edge_tail.append(e | (left_e << 2))
        ray_f -= 2*left_f
        ray_r -= 2*left_r
        ray_e -= 2*left_e
        strip.tick += 1
        strip.bits ^= (strip.bits >> 1) | (strip.bits >> 2)


def validate(program, word, trial):
    """Check against the source machine and an independent tap computation."""
    forward_local.validate(program, word, trial)
    if len(trial.edge_tail) != trial.strip.tick+1:
        raise AssertionError("Marker did not start on tick zero")
    if trial.marker.h != sum(b >> 2 for b in trial.edge_tail):
        raise AssertionError("Marker displacement")
    if len(trial.bells) != 1:
        raise AssertionError("Survey pair still active")
    q = Board(0, header(program))
    p = q.P
    offset = launch(0, word)
    contacts = q.offsets(3*(len(word)+len(trial.writes))+2)
    ports, turns, writes = [], [], []

    def park(rank, age, kind):
        distance = contacts[rank]
        start = p*(age-offset)
        if ports:
            start += (-2-ports[-1].ray)//2
        end = p*(age-offset)+(distance-2)//2
        expected = Port(start, end, -distance, kind)
        ports.append(expected)
        if start > end or end >= len(trial.edge_tail):
            raise AssertionError(("contact", expected))
        if any(b != 6 for b in trial.edge_tail[start:end]):
            raise AssertionError(("motion", expected))
        if trial.edge_tail[end] == 2 or trial.edge_tail[end] >> 2:
            raise AssertionError(("departure from 01", expected))

    park(0, offset, "first")
    for i in range(1, len(word)+1):
        park(3*i, launch(3*i, word[i:])+2*8**i, "input")
    k = 3*len(word)
    park(k+1, 14 << k, "initial")
    for event in trial.events:
        if not ports[-1].arrival < event.start:
            raise AssertionError(("unready", ports[-1], event))
        tick = event.seen
        for b in program.rules[event.slot] if event.value else "":
            v = int(b)
            old = ports[-1].ray
            side = 1 if old % 2 else 2
            delay = (-2-old)//2
            unit = p << k
            for index in (0, 1, 5, 6):
                turns.append(((24+4*index)*unit-p*offset+delay, index))
            read = tick+(20+2*v)*unit
            finish = read+96*unit
            before = int(bool(trial.edge_tail[tick] & side))
            after = int(bool(trial.edge_tail[read] & side))
            if before ^ after != v:
                raise AssertionError(("payload", tick, read, old))
            park(k+4, (48+32*v) << k, "one" if v else "zero")
            port = ports[-1]
            if not read < port.start <= port.arrival < finish:
                raise AssertionError(("turn", read, port, finish))
            writes.append(Mark(tick, read, finish, old, before, after,
                               port.start, port.arrival, port.ray))
            k += 3
            tick = finish
        if tick != event.finish:
            raise AssertionError(("write count", event))
    if ports != trial.marker.ports:
        raise AssertionError(("marker", ports, trial.marker.ports))
    if writes != trial.writes:
        raise AssertionError(("readback", writes, trial.writes))
    if turns != trial.turns:
        raise AssertionError(("steering", turns, trial.turns))


def samples(trial):
    """Include the header pair, the initial survey and the two live pairs."""
    def edge():
        bits = ("00", "10", "01", "11")
        ray = -3
        for tick, byte in enumerate(trial.edge_tail):
            yield tick, tick+ray, bits[byte & 3]
            ray -= 2*(byte >> 2)

    def front_and_survey():
        end = trial.bells[0].tick
        yield from trial.strip.samples
        front = rear = -3
        bits = ("00", "10", "01", "11")
        for tick, byte in enumerate(trial.tail, trial.strip.p):
            yield tick, tick+front, bits[byte & 3]
            front -= 2*((byte >> 4) & 1)
            if tick <= end:
                yield tick, tick+rear, bits[(byte >> 2) & 3]
                rear -= 2*(byte >> 5)

    yield from merge(edge(), front_and_survey(), key=lambda q: q[0])


def verify(program, word, trial, backend="auto"):
    """Independent native light-cone replay with no interventions."""
    validate(program, word, trial)
    windows = samples(trial)
    while batch := list(islice(windows, 131072)):
        name, bits = sample(trial.strip.row, ((t, i, 2) for t, i, _ in batch), backend)
        for probe, raw in zip(batch, bits, strict=True):
            if raw != probe[2]:
                raise AssertionError(("sample", probe, raw))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=3)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(p.rules):
        parser.error("Mark outside program")
    trial = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)), args.events)
    validate(p, args.word, trial)
    for j, e in enumerate(trial.events):
        print(j, e)
    for port in trial.marker.ports:
        print(port)
    for mark in trial.writes:
        print(mark)
    count = (len(trial.tail)+len(trial.edge_tail)+len(trial.strip.samples)
             +trial.bells[0].tick-trial.strip.p+1)
    print("pair samples", count, "reported", any(e.reports(args.mark) for e in trial.events))
    if args.verify:
        print("full raw replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
