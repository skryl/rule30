"""A real-time Queue reader with strictly local, bounded-speed sensing.

Two pair sensors use a count of left moves and a saturating zero-run
meter each. One additional walker can recognize the origin. The
controller never tests a ray index, a time stamp or an unbounded row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import islice

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import period
from research.forward.duet.forward_tandem import Cursor, unpack
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def serial(strip, size):
    """A stationary adjacent pair during the fixed header window."""
    delay = 2*period(strip.d)-1
    strip._elapse(delay)
    left, right = [], []
    for j in range(strip.d+1):
        pair = strip._raw(strip.d-j, 2)
        left.append(int(pair[0]))
        right.append(int(pair[1]))
        strip._elapse(1)
    bits = []
    for _ in range(strip.d):
        bits.append(str(left[0]))
        previous = [a ^ (b | c) for a, b, c in zip(left[1:], left, right)]
        right, left = left, previous
    strip._elapse(strip.p-strip.tick)
    width = strip.d//size
    data = "".join(reversed(bits))
    return [unpack(data[i:i+width]) for i in range(0, strip.d, width)]


class Sensor:
    def __init__(self, p):
        self.period = p
        self.h = 0
        self.zeros = 0
        self.side = None
        self.phase = 0

    def arm(self):
        self.side = None
        self.phase = 0
        self.zeros = 0

    def signal(self, raw):
        # On the left ray the current bit also belongs to the test.
        if (self.side is not None and self.phase % self.period == 0 and
                self.zeros == self.h and (self.side != 1 or not raw & 1)):
            return self.phase//self.period
        return None

    def move(self, raw):
        # In the low two bits, bit zero is left and bit one is right.
        if self.side is None:
            if raw == 2:
                self.h += 1
                return True
            self.side = 1 if raw == 3 else 2
        if raw & self.side:
            self.zeros = 0
        elif self.zeros < self.h:
            self.zeros += 1
        self.phase = (self.phase+1) % (7*self.period)
        return False


def decode(second, residue):
    if residue == 1:
        return 0 if second else 1
    if second and residue == 4:
        return None
    if not second and residue == 2:
        return "second"
    raise ValueError("The observed signal is outside the Queue protocol")


@dataclass(frozen=True)
class Event:
    slot: int
    value: int | None
    start: int
    seen: int
    finish: int
    lag: int
    new_lag: int

    def reports(self, mark):
        if mark is None:
            return self.value is None
        return self.slot == mark and self.value == 1


@dataclass(frozen=True)
class Bell:
    kind: str
    tick: int
    lag: int


class Trial:
    """The controller receives just two pairs and the walker's origin flag.

    Tick, lag and motion snapshots in the logs are ignored by all decisions.
    The supplied event bound stops a replay at a command boundary.
    """

    def __init__(self, row, size, d):
        if d < 1 or size < 1 or d % size:
            raise ValueError("Invalid program dimensions")
        self.strip = Cursor(row, d)
        self.table = serial(self.strip, size)
        self.rear, self.front = Sensor(self.strip.p), Sensor(self.strip.p)
        self.slot = 0
        self.mode = "prepare"
        self.rear_second = False
        self.front_second = False
        self.label = None
        self.pending = []
        self.site, self.fraction = -self.strip.p, 0
        self.events, self.bells = [], []
        self.front_signals, self.rear_signals = [], []
        self.tail = bytearray()

    def open(self):
        self.mode = "read"
        self.front_second = False
        self.front.arm()
        self.start = self.strip.tick
        self.lag = self.front.h

    def close(self, bound):
        self.events.append(Event(self.slot, self.value, self.start, self.seen,
                                 self.strip.tick, self.lag, self.front.h))
        if self.value is None or len(self.events) == bound:
            return True
        self.slot = (self.slot+1) % len(self.table)
        self.open()
        return False

    def hear(self, raw):
        r = self.rear.signal(raw)
        if r is None:
            return
        self.rear_signals.append((self.strip.tick, self.rear.h, r))
        self.rear.arm()
        if self.label is None:
            v = decode(self.rear_second, r)
            self.rear_second = v == "second"
            if v is not None:
                return
            self.mode = "align"
            self.label = "skip"
            kind = "first"
        else:
            kind = self.label
            self.label = {"skip": "rise", "rise": "fall", "fall": "skip"}[kind]
            if self.mode == "wait" and kind == "rise":
                self.mode = "ride"
            elif self.mode == "ride" and kind == "fall":
                self.mode = "home"
        self.bells.append(Bell(kind, self.strip.tick, self.rear.h))

    def event(self, raw, bound):
        home = self.site == 0 and self.fraction == 0
        if self.mode == "align" and home:
            self.open()
        elif self.mode == "home" and home:
            self.pending = self.pending[1:]
            if self.pending:
                self.mode = "wait"
            else:
                return self.close(bound)
        if self.mode != "read":
            return False
        r = self.front.signal(raw)
        if r is None:
            return False
        self.front_signals.append((self.strip.tick, self.front.h, r))
        v = decode(self.front_second, r)
        if v == "second":
            self.front_second = True
            self.front.arm()
            return False
        self.value, self.seen = v, self.strip.tick
        self.pending = self.table[self.slot] if v == 1 else []
        if self.pending:
            self.mode = "wait"
            return False
        return self.close(bound)

    def walk(self, left):
        if self.mode == "prepare":
            speed = 43 if left else -41 if self.rear_second else -69
        elif self.mode == "align":
            speed = 43
        elif self.mode == "read":
            return
        elif self.mode == "ride" and not left:
            speed = -42-self.pending[0]
        else:
            speed = 16
        displacement, self.fraction = divmod(self.fraction+speed, 128)
        self.site += displacement


def observe(row, size, d, bound):
    if bound < 1:
        raise ValueError("Need a positive replay length")
    result = Trial(row, size, d)
    strip = result.strip
    ray_f = ray_r = -3
    while True:
        # Environment only. The pairs see the two low bits each.
        if min(ray_f, ray_r) < strip.bottom:
            strip._cover(min(ray_f, ray_r)-63)
        f = (strip.bits >> (ray_f-strip.bottom)) & 3
        r = (strip.bits >> (ray_r-strip.bottom)) & 3
        result.hear(r)
        if result.event(f, bound):
            result.tail.append(f | (r << 2))
            return result
        left_r = result.rear.move(r)
        left_f = result.mode == "read" and result.front.move(f)
        result.walk(left_r)
        result.tail.append(f | (r << 2) | (left_f << 4) | (left_r << 5))
        ray_f -= 2*left_f
        ray_r -= 2*left_r
        strip.tick += 1
        strip.bits ^= (strip.bits >> 1) | (strip.bits >> 2)


def validate(program, word, trial):
    """Check nominal ages, actual reports, left moves and all steering."""
    p = trial.strip.p
    initial = launch(0, word)

    def date(j, tape):
        return p*(16*8**(j+len(tape))+launch(3*j, tape)+8**j-initial)

    def signals(first, reports):
        previous, old_lag = first
        for tick, h, phase in reports:
            s = initial+(previous-old_lag)//p
            delta = s & -s
            if (tick-h != previous-old_lag+delta*p or h < old_lag
                    or h >= delta*p or phase != delta % 7):
                raise AssertionError(("search", tick, h, phase))
            previous, old_lag = tick, h
        return previous, old_lag

    if trial.table != [list(map(int, rule)) for rule in program.rules]:
        raise AssertionError("Incorrect serial header")
    if trial.site != 0 or trial.fraction != 0:
        raise AssertionError("Walker failed to return")
    if trial.front.h != sum((v >> 4) & 1 for v in trial.tail):
        raise AssertionError("Front position")
    if trial.rear.h != sum(v >> 5 for v in trial.tail):
        raise AssertionError("Rear position")
    signals((p, 0), trial.rear_signals)
    for i, bell in enumerate(trial.bells):
        kind = ("skip", "rise", "fall")[(i-1) % 3] if i else "first"
        t = p*((8**(len(word)+1) << i)-initial)
        if bell.kind != kind or bell.tick != t+bell.lag:
            raise AssertionError(("bell", bell))
    states = program.states(word, len(trial.events))
    source = iter(trial.front_signals)
    lag = 0
    for j, event in enumerate(trial.events):
        slot, tape = next(states)
        bit = int(tape[0]) if tape else None
        start = date(j, tape)+lag
        tick, h = signals((start, lag), list(islice(source, 1 if bit == 1 else 2)))
        if tape:
            seen = date(j+1, tape[1:])+h
            finish = date(j+1, tape[1:]+(program.rules[slot] if bit else ""))+h
        else:
            seen = finish = p*(24*8**j-initial)+h
        expected = Event(slot, bit, start, seen, finish, lag, h)
        if event != expected or tick != seen:
            raise AssertionError(("event", tape, event, expected))
        lag = h
    if next(source, None) is not None:
        raise AssertionError("Unexpected front signal")


def samples(trial):
    """Expand the two simultaneous pair streams, one byte per tick."""
    yield from trial.strip.samples
    bits = ("00", "10", "01", "11")
    f = r = -3
    for tick, v in enumerate(trial.tail, trial.strip.p):
        yield tick, tick+f, bits[v & 3]
        yield tick, tick+r, bits[(v >> 2) & 3]
        f -= 2*((v >> 4) & 1)
        r -= 2*(v >> 5)


def verify(program, word, trial, backend="auto"):
    """Direct full-cone replays in bounded batches, with no interventions."""
    validate(program, word, trial)
    windows = samples(trial)
    while probes := list(islice(windows, 131072)):
        name, bits = sample(trial.strip.row, ((t, i, 2) for t, i, _ in probes), backend)
        for probe, raw in zip(probes, bits, strict=True):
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
    print("bells", trial.bells)
    print("pair samples", 2*len(trial.tail)+len(trial.strip.samples),
          "reported", any(e.reports(args.mark) for e in trial.events))
    if args.verify:
        print("full raw replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
