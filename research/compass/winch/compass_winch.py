"""One moving adjacent pair and four fixed-origin walkers for Queue.

The reader receives a raw pair and four origin flags. The simulation
keeps a separate log for an independent light-cone check. A tested
event bound limits complete commands and a tick bound limits work.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import islice

from research.compass_queue.overview.compass_queue import body, encode, header, launch
from research.compass.trident.compass_trident import Sensor
from research.forward.local.forward_local import decode, serial
from research.forward.duet.forward_tandem import Cursor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


class Walker:
    __slots__ = ("site", "part", "denominator")

    def __init__(self, denominator, units=0):
        self.denominator = denominator
        self.site, self.part = divmod(7*units, denominator)

    def small(self, substeps):
        change, self.part = divmod(self.part+substeps, self.denominator)
        self.site += change

    def move(self, units):
        self.small(7*units)

    def origin(self):
        return self.site == 0 and self.part == 0


class Lane(Sensor):
    __slots__ = ("fourth",)

    def __init__(self, p, d):
        denominator = 7*(8+2*(1 << d))
        self.x = Walker(denominator, p)
        self.y = Walker(denominator)
        self.z = Walker(denominator)
        self.fourth = Walker(denominator)
        self.shade = 1
        self.arm()

    @property
    def h(self):
        raise AttributeError("A lane does not measure its lag")


@dataclass(frozen=True)
class Event:
    slot: int
    bit: int | None
    start: int
    seen: int
    finish: int
    lag: int
    after_read: int
    after_write: int
    survey: int | None
    extra: int | None
    capture: int | None
    turns: tuple[int, ...]

    def reports(self, mark):
        if mark is None:
            return self.bit is None
        return self.slot == mark and self.bit == 1


class Film:
    """The simulation environment alone handles coordinates and times."""

    def __init__(self, row, size, d, limit):
        if size < 1 or d < 1 or d % size:
            raise ValueError("Invalid program dimensions")
        self.strip = Cursor(row, d)
        self.table = serial(self.strip, size)
        self.ray = -3
        self.limit = limit
        self.tail = bytearray()

    @property
    def tick(self):
        return self.strip.tick

    @property
    def lag(self):
        return (-3-self.ray)//2

    def raw(self):
        if self.ray < self.strip.bottom:
            self.strip._cover(self.ray-63)
        return (self.strip.bits >> (self.ray-self.strip.bottom)) & 3

    def move(self, west=False):
        strip = self.strip
        if strip.tick >= self.limit:
            raise TimeoutError("Exceeded the raw replay tick bound")
        self.tail.append(self.raw() | (west << 2))
        if west:
            self.ray -= 2
        strip.bits ^= (strip.bits >> 1) | (strip.bits >> 2)
        strip.tick += 1


class Trial:
    def __init__(self, row, size, d, limit):
        self.film = Film(row, size, d, limit)
        self.p = self.film.strip.p
        self.lane = Lane(self.p, d)
        self.events = []
        self.searches = []

    def seek(self, rate):
        f, lane = self.film, self.lane
        while True:
            raw = f.raw()
            shade = lane.signal(raw)
            if shade is not None:
                self.searches.append((f.tick, f.lag, shade))
                return shade
            west = lane.move(raw)
            if not west:
                lane.fourth.move(rate)
            f.move(west)

    def read(self, rate=0):
        a = decode(False, self.seek(rate))
        return decode(True, self.seek(rate)) if a == "second" else a

    def release(self):
        """Rotate the four roles, using only the origin flags."""
        f, lane = self.film, self.lane
        x, y, z, m = lane.x, lane.y, lane.z, lane.fourth
        while not x.origin():
            x.move(-1)
            z.move(3)
            m.move(-1)
            f.move()
        while not y.origin():
            y.move(-1)
            x.move(1)
            z.move(3)
            m.move(-1)
            f.move()
        while not m.origin():
            m.move(-1)
            z.move(1)
            f.move()
        return x, y, z, m

    def reset(self, hand, a, b, deadline):
        """Play the west marker motion. Keep the pair on its east rays."""
        f, lane = self.film, self.lane
        for _ in range(self.p):
            a.move(1)
            deadline.small(-1)
            f.move()
        high = False
        shade = 1
        while not hand.origin():
            hand.move(-1)
            a.move(-1)
            b.move(2 if high else 1)
            if a.origin():
                a, b = b, a
                high = True
                shade = (2*shade) % 7
            deadline.small(-1)
            f.move()
        if high:
            while not a.origin():
                a.move(-1)
                hand.move(1)
                b.move(1)
                deadline.small(-1)
                f.move()
            hand, a = a, hand
        while not deadline.origin():
            deadline.small(-1)
            f.move()
        lane.x, lane.y, lane.z, lane.fourth = a, b, hand, deadline
        lane.shade = shade
        lane.arm()

    def expand(self, short, x, y, z, m):
        """Stretch until the one-step transfers have brought X home."""
        f = self.film
        turns = []
        while True:
            if not short:
                x.move(-1)
                y.move(1)
            z.small(-1)
            m.small(8)
            f.move()
            if short or x.origin():
                z.small(-1)
                m.small(-8)
                f.move()
                hand, a = (x, y) if short else (y, x)
                self.reset(hand, a, m, z)
                turns.append(f.tick)
                return tuple(turns)
            while not z.origin():
                z.small(-1)
                m.small(8)
                f.move()
            turns.append(f.tick)
            m, z = z, m

    def write(self, bits):
        f = self.film
        count = 0
        while self.read(-8) is not None:
            count = min(2, count+1)
        survey = f.tick
        self.seek(6+body(bits))
        extra = f.tick
        roles = self.release()
        capture = f.tick
        turns = self.expand(count < 2, *roles)
        return survey, extra, capture, turns

    def command(self, slot):
        f = self.film
        start, lag = f.tick, f.lag
        bit = self.read()
        seen, after = f.tick, f.lag
        plan = f.table[slot] if bit == 1 else []
        log = self.write("".join(map(str, plan))) if plan else (None, None, None, ())
        self.events.append(Event(slot, bit, start, seen, f.tick, lag, after, f.lag, *log))
        return bit is not None


def observe(row, size, d, bound, limit=10_000_000):
    if bound < 1:
        raise ValueError("Need a positive event bound")
    t = Trial(row, size, d, limit)
    slot = 0
    for _ in range(bound):
        if not t.command(slot):
            break
        slot = (slot+1) % size
    t.film.tail.append(t.film.raw())
    return t


def validate(program, word, trial):
    """Check all records, appointments and scaled openings after the run."""
    p, origin = trial.p, launch(0, word)
    f = trial.film
    if f.table != [list(map(int, rule)) for rule in program.rules]:
        raise AssertionError("Header")
    if f.lag != sum(x >> 2 for x in f.tail):
        raise AssertionError("West steps")
    if len(f.tail) != f.tick-p+1:
        raise AssertionError("Uneven time stream")
    if not trial.lane.fourth.origin():
        raise AssertionError("The fourth walker did not return")
    pairs = iter(trial.searches)
    state = program.states(word, len(trial.events))
    n = lag = 0

    def check_read(tape, age, old):
        bit = int(tape[0]) if tape else None
        for _ in range(1 if bit == 1 else 2):
            tick, h, shade = next(pairs)
            span = age & -age
            age += span
            if tick != p*(age-origin)+h or not old <= h < p*span or shade != span % 7:
                raise AssertionError(("record", tick, h, shade, age, span))
            old = h
        return age, old

    for e in trial.events:
        slot, tape = next(state)
        bit = int(tape[0]) if tape else None
        age = launch(3*n, tape)+8**n
        start = p*(age-origin)+lag
        age, h = check_read(tape, age, lag)
        seen = p*(age-origin)+h
        bits = program.rules[slot] if bit else ""
        n += 1
        tail = tape[1:]
        plan = (None, None, None, ())
        new_lag = h
        if bits:
            q = 8**(n+len(tail))
            left = tail
            while True:
                age, new_lag = check_read(left, age, new_lag)
                if not left:
                    break
                left = left[1:]
            if age != 8*q:
                raise AssertionError("Survey age")
            survey = p*(age-origin)+new_lag
            age, new_lag = check_read("1", age, new_lag)
            if age != 16*q or new_lag <= len(tail):
                raise AssertionError("Scale and lag")
            extra = p*(age-origin)+new_lag
            expansions = 1 if len(tail) < 2 else new_lag
            opening = launch(3*n, tail+bits)+8**n
            stamps = [p*(8**i*opening-origin)+new_lag for i in range(1, expansions+2)]
            plan = (survey, extra, stamps[0], tuple(stamps[1:]))
            n += expansions+1
            age = launch(3*n, tail+bits)+8**n
        finish = p*(age-origin)+new_lag
        expect = Event(slot, bit, start, seen, finish, lag, h, new_lag, *plan)
        if expect != e:
            raise AssertionError((e, expect))
        lag = new_lag
    if next(pairs, None) is not None:
        raise AssertionError("Extra searches")


def samples(trial):
    f = trial.film
    yield from f.strip.samples
    ray = -3
    words = ("00", "10", "01", "11")
    for tick, event in enumerate(f.tail, trial.p):
        yield tick, tick+ray, words[event & 3]
        ray -= 2*(event >> 2)


def verify(program, word, trial, backend="auto"):
    validate(program, word, trial)
    windows = samples(trial)
    while batch := list(islice(windows, 131072)):
        name, values = sample(trial.film.strip.row, ((t, i, 2) for t, i, _ in batch), backend)
        for reading, raw in zip(batch, values, strict=True):
            if raw != reading[2]:
                raise AssertionError((reading, raw))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=2)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--limit", type=int, default=10_000_000)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(p.rules):
        parser.error("Mark outside program")
    t = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)),
                args.events, args.limit)
    validate(p, args.word, t)
    for event in t.events:
        print(event)
    print("pair samples", len(t.film.tail)+len(t.film.strip.samples),
          "reported", any(e.reports(args.mark) for e in t.events))
    if args.verify:
        print("full raw replay", verify(p, args.word, t, args.backend))


if __name__ == "__main__":
    main()
