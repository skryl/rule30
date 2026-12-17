"""Two one-way cursors reading strict blank records on the original Queue.

Only the launch of the installed finite patch is supplied. The number
of rules and the header width fix the finite table and strobe size.
Times in the event log are for validation, never control.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode, header, launch
from research.compass.tally.compass_tally import evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Record:
    start: int
    end: int
    ray: int
    residue: int
    rate: int


@dataclass(frozen=True)
class Event:
    slot: int
    value: int | None
    start: int
    seen: int
    next_main: int
    rear: int
    next_rear: int

    def reports(self, mark):
        if mark is None:
            return self.value is None
        return self.slot == mark and self.value == 1


@dataclass
class Trial:
    main: "Cursor"
    rear: "Cursor"
    events: list[Event]


class Cursor:
    """Simulate the environment in moving coordinates, with a clipped strip.

    Widening the strip from the original seed is a simulator operation.
    The cursor itself never reads a previously visited time.
    """

    def __init__(self, row, d):
        if row.right != "0" or row.start+len(row.data) > d+2:
            raise ValueError("Need the original right edge and zero tail")
        self.row = row
        self.d = d
        self.p = 16*period(d)
        self.tick = 0
        self.anchor = -3
        self.records = []
        self.samples = []
        self._cover(-64)

    def _cover(self, left):
        self.bottom = left
        seed = int(cone(self.row, self.bottom, self.d+2)[::-1], 2)
        self.bits = evolve(seed, self.tick)

    def _elapse(self, duration):
        self.tick += duration
        self.bits = evolve(self.bits, duration)

    def _raw(self, ray, width):
        if ray < self.bottom:
            self._cover(ray-63)
        value = (self.bits >> (ray-self.bottom)) & ((1 << width)-1)
        raw = f"{value:0{width}b}"[::-1]
        self.samples.append((self.tick, self.tick+ray, raw))
        return raw

    def table(self, size):
        delay = 2*period(self.d)-1
        self._elapse(delay)
        payload = self._raw(1, self.d)
        self._elapse(self.p-delay)
        width = self.d//size
        return [unpack(payload[j:j+width]) for j in range(0, self.d, width)]

    def hold(self):
        self._elapse(self.p)

    def _locate(self):
        while self._raw(self.anchor, 1) == "0":
            self.anchor -= 1

    def begin(self):
        self._locate()
        self.target = self.anchor

    def probe(self):
        self.hold()
        if "1" in self._raw(self.anchor, -2-self.anchor):
            return False
        self._locate()
        return True


def unpack(raw):
    """An appendant from the finite header, least significant digit first."""
    number = 2*int(raw[::-1], 2)
    result = []
    while number:
        number, digit = divmod(number, 8)
        if digit not in (4, 6):
            raise ValueError("Invalid Queue header")
        result.append(int(digit == 6))
    return result


def record(lead, follow=None, rate=0):
    """The only timing state of a chase is the phase modulo 28."""
    start = lead.tick
    lead.begin()
    phase = 0
    while True:
        found = lead.probe()
        if phase % 4 < rate:
            follow.hold()
        phase = (phase+1) % 28
        if found:
            break
    lead.records.append(Record(start, lead.tick, lead.target, phase % 7, rate))
    return phase % 7


def read(cursor):
    h = record(cursor)
    if h == 1:
        return 1
    if h == 2:
        k = record(cursor)
        if k == 1:
            return 0
        if k == 4:
            return None
    raise ValueError("Input is outside the certified Queue protocol")


def observe(row, size, d, bound, cursor=Cursor):
    if size < 1 or d < 1 or d % size or bound < 1:
        raise ValueError("Need program dimensions and a positive replay length")
    main = cursor(row, d)
    rear = cursor(row, d)
    table = main.table(size)
    rear.hold()
    while read(rear) is not None:
        pass
    events = []
    slot = 0
    for _ in range(bound):
        start, before = main.tick, rear.tick
        value = read(main)
        seen = main.tick
        if value == 1:
            for bit in table[slot]:
                record(rear, main, 2+bit)
                record(rear)
                record(rear)
        events.append(Event(slot, value, start, seen, main.tick, before, rear.tick))
        if value is None:
            break
        slot = (slot+1) % size
    return Trial(main, rear, events)


def validate(program, word, trial):
    """The independent proof coordinates, including actual append durations."""
    p = 16*period(len(header(program)))
    initial = launch(0, word)
    for cursor in (trial.main, trial.rear):
        last_time, last_ray = 0, -2
        for r in cursor.records:
            s = initial+r.start//p
            gap = s & -s
            if (r.start % p or r.end-r.start != p*gap or gap % 7 != r.residue
                    or r.start < last_time or r.ray >= last_ray):
                raise AssertionError(("record", r, gap))
            last_time, last_ray = r.end, r.ray
    states = program.states(word, len(trial.events))
    for j, event in enumerate(trial.events):
        slot, tape = next(states)
        q = 8**(j+len(tape))
        a = p*(launch(3*j, tape)+8**j-initial)
        c = p*(8*q-initial)
        if not tape:
            expected = Event(slot, None, a, c, c, c, c)
        else:
            b = int(tape[0])
            symbol = program.rules[slot] if b else ""
            seen = p*(launch(3*j+3, tape[1:])+8**(j+1)-initial)
            moved = seen+p*q*body(symbol)
            rear = p*(8*q*8**len(symbol)-initial)
            expected = Event(slot, b, a, seen, moved, c, rear)
        if event != expected:
            raise AssertionError(("source", tape, event, expected))


def verify(program, word, trial, backend="auto"):
    """Verify every recorded sample and every entry band on one light cone."""
    validate(program, word, trial)
    probes = []
    for cursor in (trial.main, trial.rear):
        probes.extend(cursor.samples)
        for r in cursor.records:
            probes.append((r.start, r.start+r.ray, "1"+"0"*(-3-r.ray)+"1"))
    probes.sort()
    name, bits = sample(trial.main.row, ((t, x, len(s)) for t, x, s in probes), backend)
    for probe, raw in zip(probes, bits, strict=True):
        if probe[2] != raw:
            raise AssertionError(("orbit", probe, raw))
    return name


def run(cursor, description):
    parser = ArgumentParser(description=description)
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
    trial = observe(row, len(program.rules), len(header(program)), args.events, cursor)
    validate(program, args.word, trial)
    for j, event in enumerate(trial.events):
        print(j, event)
    print("record residues", [r.residue for r in trial.main.records])
    print("main samples", len(trial.main.samples), "rear samples", len(trial.rear.samples),
          "reported", any(e.reports(args.mark) for e in trial.events))
    if args.verify:
        print("full raw replay", verify(program, args.word, trial, args.backend))


if __name__ == "__main__":
    run(Cursor, __doc__)
