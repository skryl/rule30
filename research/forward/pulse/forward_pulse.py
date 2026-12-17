"""Queue from adjacent pairs, first contacts and two external timing units.

The default observer takes only the program dimensions and the orbit. A
scout on the same orbit releases the main pair at a synchronization bell.
The one-pair variant takes a dyadic scale instead. Both are external
observers, with no changes made to the cellular automaton.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import evolve, period
from research.forward.delay.forward_delay import Sensor, magnitude
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Clock:
    phase: int
    front: int
    rear: int

    def move(self, size, amount):
        return Clock((self.phase+1) % size, 8*self.front,
                     self.rear << (3*(amount.bit_length()//3)))

    def wait(self, d, bit, amount, shifted):
        extra = 64*((1 << (3*(amount.bit_length()//3)))-1) if shifted else 0
        return ((94 if bit else 96)+112*d)*self.front+(amount+extra)*self.rear


@dataclass(frozen=True)
class Contact:
    start: int
    arrival: int
    hit: int
    ray: int
    bell: int
    bit: int


class Pair(Sensor):
    """The ray coordinate and sample log belong to the simulator."""

    def __init__(self, row, d, ray, reduce):
        super().__init__(row, d+1, reduce)
        self.ray = ray
        self.contacts = []

    def bit(self, cycle):
        if not self.reduce:
            return super().bit(cycle)
        t = self.tick % cycle
        if self.bottom is None or self.ray < self.bottom or t < self.t0:
            self.bottom = self.ray-63
            self.bits = int(cone(self.row, self.bottom, self.edge+1)[::-1], 2)
            self.t0 = 0
        self.bits = evolve(self.bits, t-self.t0)
        self.t0 = t
        bit = self.bits >> (self.ray-self.bottom) & 1
        self.log.append((self.tick, self.tick+self.ray, bit))
        return bit

    def left(self, cycle):
        self.ray -= 1
        value = self.bit(cycle)
        self.ray += 1
        return value

    def window(self, front):
        start = self.tick
        cycle = 16*front
        ready = True
        remaining = 8*front
        while remaining:
            if self.bit(cycle):
                if ready:
                    arrival = self.tick
                    ready = False
                if self.left(cycle):
                    side = 1
                    break
                self.ray -= 2
            elif not ready:
                side = 0
                break
            self.wait(1)
            remaining -= 1
        else:
            raise ValueError("No pulse contact before the bell")
        hit = self.tick
        self.wait(remaining)
        flag = self.left(cycle) if side else self.bit(cycle)
        self.contacts.append(Contact(start, arrival, hit, self.ray-side, self.tick, flag))
        return flag

    def sense(self, front):
        if not self.window(front):
            self.wait(18*front)
            return 1
        self.wait(10*front)
        return None if self.window(front) else 0


def scout(pair, unit):
    """Pass one decision to the second timer in each interval."""
    pair.wait(17*unit)
    bell = 64*unit
    while True:
        value = pair.sense(unit)
        if pair.tick >= bell:
            raise AssertionError("Scout missed release bell")
        if value is None:
            return unit, bell
        pair.wait((94 if value else 96)*unit)
        if pair.tick <= bell:
            raise AssertionError("Next scan starts before the bell")
        bell += 448*unit
        unit *= 8


def setup(pair, size, d, p):
    """Load the program after the synchronization bell."""
    delay = 2*period(d)-1
    payload = []
    for k in range(d):
        pair.wait(p+(delay if k == 0 else 0), shift=True)
        payload.append(str(pair.bit(p)))
    bits = "".join(reversed(payload))
    width = d//size
    table = [2*int(bits[i:i+width][::-1], 2) for i in range(0, d, width)]
    pair.wait((17+16*d)*p-(d*p+delay)-2, shift=True)
    pair.wait(1, shift=True)
    pair.wait(1, shift=True)
    return table


@dataclass(frozen=True)
class Event:
    clock: Clock
    value: int | None
    contacts: tuple[Contact, ...]
    close: int

    def reports(self, mark):
        if mark is None:
            return self.value is None
        return self.clock.phase == mark and self.value == 1


@dataclass
class Trial:
    first: Pair | None
    second: Pair
    events: list[Event]


def observe(row, size, d, bound, reduce=True, one=False):
    if size < 1 or d < 1 or d % size or bound < 1:
        raise ValueError("Need program dimensions and a positive replay length")
    p = 16*period(d)
    first = None
    if one:
        v, delay = magnitude(row), 0
    else:
        first = Pair(row, d, -2, reduce)
        v, delay = scout(first, p)
    second = Pair(row, d, d+1, reduce)
    second.wait(delay)
    table = setup(second, size, d, p)
    clock = Clock(0, p, v)
    events = []
    for _ in range(bound):
        k = len(second.contacts)
        bit = second.sense(clock.front)
        events.append(Event(clock, bit, tuple(second.contacts[k:]), second.tick))
        if bit is None:
            break
        amount = table[clock.phase] if bit else 0
        second.wait(clock.wait(d, bit, amount, not one))
        clock = clock.move(size, amount)
    return Trial(first, second, events)


def validate(program, word, trial):
    """Independent source and launch checks. These never steer the pairs."""
    d = len(header(program))
    p = 16*period(d)
    first = trial.first
    if first:
        if first.tick != 44*(p << (3*len(word)))-p*launch(0, word):
            raise AssertionError(("last scout tick", first.tick))
        if [c.bit for c in first.contacts] != [
                x for b in word for x in ([0] if b == "1" else [1, 0])]+[1, 1]:
            raise AssertionError(("scout", first.contacts))
    states = program.states(word, len(trial.events))
    for j, event in enumerate(trial.events):
        phase, tape = next(states)
        u = p << (3*j)
        v = u << (3*len(tape))
        bit = int(tape[0]) if tape else None
        if event.clock != Clock(phase, u, v) or event.value != bit:
            raise AssertionError(("source", j, tape, event))
        true_tick = p*(launch(3*j, tape)-launch(0, word))
        close = true_tick+(43+16*d)*u+(64*v if first else 0)
        if event.close != close:
            raise AssertionError(("clock", close, event))
        for index, hit in enumerate(event.contacts):
            if hit.bell != close-(18*u if index == 0 else 0) or hit.bell-hit.start != 8*u:
                raise AssertionError(("bell", close, hit))
    for pair in (first, trial.second):
        if pair:
            anchor = -2
            for hit in pair.contacts:
                if (hit.arrival-hit.start != (-2-anchor)//2
                        or hit.hit-hit.start != (-2-hit.ray)//2
                        or hit.hit >= hit.bell or hit.ray >= anchor):
                    raise AssertionError(("contact", anchor, hit))
                anchor = hit.ray+((-2-hit.ray) % 2)


def verify(program, word, trial, backend="auto"):
    """Replay all raw samples plus the complete starting gap of every pulse."""
    validate(program, word, trial)
    checks = []
    for pair in (trial.first, trial.second):
        if pair:
            checks.extend((t, x, str(bit)) for t, x, bit in pair.log)
            for hit in pair.contacts:
                checks.append((hit.start, hit.start+hit.ray, "1"+"0"*(-3-hit.ray)+"1"))
    checks.sort()
    used, results = sample(trial.second.row, ((t, x, len(s)) for t, x, s in checks), backend)
    for check, bits in zip(checks, results, strict=True):
        if check[2] != bits:
            raise AssertionError(("orbit", check, bits))
    return used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=4)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--one", action="store_true", help="Use the initial dyadic scale")
    parser.add_argument("--direct", action="store_true", help="Disable period reduction")
    parser.add_argument("--verify", action="store_true", help="Replay full times independently")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(program.rules):
        parser.error("Mark outside program")
    row = encode(program, args.word, args.backend)
    trial = observe(row, len(program.rules), len(header(program)), args.events,
                    not args.direct, args.one)
    validate(program, args.word, trial)
    if trial.first:
        print("scout", len(trial.first.log), "samples through tick", trial.first.tick)
    for j, event in enumerate(trial.events):
        print(j, event)
    print("main", len(trial.second.log), "samples, reported",
          any(e.reports(args.mark) for e in trial.events))
    if args.verify:
        print("full raw replay", verify(program, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
