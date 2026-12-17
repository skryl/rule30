"""One adjacent Queue probe and three bounded-speed origin walkers.

Control receives only the current pair, first origin returns and
finite remainders. Trial simulates the walkers and the Rule 30 strip.
The independent timing calculation in validate runs after observation.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode, header, launch
from research.forward.local.forward_local import serial
from research.forward.rhythm.forward_rhythm import literal, select
from research.forward.duet.forward_tandem import Cursor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


class Control:
    """The finite table, slot and permutation of three physical walkers."""
    def __init__(self, table):
        self.table = table
        self.slot = 0
        self.roles = (0, 1, 2)

    def leg(self, env, target, vx, vy, vz):
        speeds = [0, 0, 0]
        for walker, velocity in zip(self.roles, (vx, vy, vz)):
            speeds[walker] = velocity
        env.race(self.roles[target], speeds)

    def exchange(self):
        x, y, z = self.roles
        self.roles = y, x, z

    def rotate(self):
        x, y, z = self.roles
        self.roles = z, x, y

    def read(self, env, mode):
        env.log("start", mode)
        while True:
            raw = env.pair()
            side = select(raw)
            if side is not None:
                break
            env.west()
        saved = literal(raw, side)
        env.log("contact", side, saved)
        survey = mode != "main"
        self.leg(env, 0, -1, 8, -36 if mode == "first" else -32 if survey else 0)
        self.exchange()
        bit = literal(env.pair(), side)
        env.log("long", bit)
        if bit != saved:
            value = 1
        else:
            self.leg(env, 0, -32, 32, -32 if survey else 0)
            self.exchange()
            bit = literal(env.pair(), side)
            value = 0 if bit != saved else None
        env.log("read", bit, value)
        return value

    def write(self, env, production):
        # All survey comparisons remain silent.
        value = self.read(env, "first")
        while value is not None:
            value = self.read(env, "survey")
        env.log("survey")
        x, y, z = self.roles
        self.roles = x, z, y
        self.leg(env, 0, -512, 2850+32*body(production), 49)
        self.leg(env, 1, 49, -1, 0)
        self.leg(env, 2, 4606, 49, -49)
        env.log("capture")

        while env.even(self.roles[1], 392):
            self.leg(env, 1, -14, -392, 49)
            self.leg(env, 0, -7, 56, 0)
            self.leg(env, 2, 49, 112, -49)
            self.exchange()
            env.log("lift")

        while env.even(self.roles[0], 196):
            self.leg(env, 0, -56, 0, 7)
            self.leg(env, 1, 64, -8, 0)
            self.rotate()
            env.log("drop")

        self.leg(env, 0, -49, 0, 0)
        self.leg(env, 1, 0, -392, 64)
        self.rotate()
        env.fixed()
        env.log("return")

    def command(self, env):
        bit = self.read(env, "main")
        env.log("signal", self.slot, bit)
        plan = self.table[self.slot] if bit == 1 else []
        if plan:
            self.write(env, "".join(map(str, plan)))
        env.log("command", self.slot, bit)
        self.slot = (self.slot+1) % len(self.table)
        return bit is not None


@dataclass(frozen=True)
class Event:
    tick: int
    ray: int
    positions: tuple[int, ...]
    tag: str
    args: tuple

    def reports(self, mark=None):
        if self.tag != "signal":
            return False
        slot, bit = self.args
        if mark is None:
            return bit is None
        return slot == mark and bit == 1


class Trial:
    """Simulate straight legs either one tick or one first return at a time."""
    def __init__(self, row, size, d, single, limit):
        self.strip = Cursor(row, d)
        self.control = Control(serial(self.strip, size))
        self.limit = limit
        self.single = single
        self.ray = -3
        self.denominator = 784*self.strip.p
        self.site = [0, 0, 0]
        self.part = [8*self.strip.p, 0, 0]
        self.events = []
        self.commands = []
        self.speeds = set()

    def log(self, tag, *args):
        positions = tuple(x*self.denominator+y for x, y in zip(self.site, self.part))
        event = Event(self.strip.tick, self.ray, positions, tag, args)
        self.events.append(event)
        if tag == "command":
            self.commands.append(event)

    def pair(self):
        return int(self.strip._raw(self.ray, 2)[::-1], 2)

    def west(self):
        self.advance(1)
        self.ray -= 2

    def fixed(self):
        self.advance(7*self.strip.p)

    def even(self, walker, scale):
        return self.part[walker] % (2*scale*self.strip.p) == 0

    def advance(self, ticks):
        if self.strip.tick+ticks > self.limit:
            raise TimeoutError("Axle replay would exceed the tick budget")
        self.strip._elapse(ticks)

    def race(self, target, speeds):
        if max(map(abs, speeds)) > self.denominator:
            raise AssertionError("Velocity exceeds one")
        self.speeds.update(speeds)
        while self.site[target] or self.part[target]:
            duration = 1
            if not self.single:
                # Only the environment may skip directly to an origin contact.
                x = self.site[target]*self.denominator+self.part[target]
                duration, remainder = divmod(-x, speeds[target])
                if duration <= 0 or remainder:
                    raise AssertionError("Invalid origin leg")
            self.advance(duration)
            for i, speed in enumerate(speeds):
                step, self.part[i] = divmod(self.part[i]+duration*speed, self.denominator)
                self.site[i] += step


def observe(row, size, d, bound, single=False, limit=25_000_000):
    if min(size, d, bound) < 1 or d % size:
        raise ValueError("Need valid dimensions and a positive event bound")
    trial = Trial(row, size, d, single, limit)
    for _ in range(bound):
        if not trial.control.command(trial):
            break
    return trial


def validate(program, word, trial):
    """Recompute the contacts, clocks and addresses from the source after the run."""
    if trial.control.table != [list(map(int, v)) for v in program.rules]:
        raise AssertionError("Wrong serial header")
    p = trial.strip.p
    origin = p*launch(0, word)
    events = iter(trial.events)
    samples = {(t, i-t): int(bits[::-1], 2) for t, i, bits in trial.strip.samples}
    ray = -3

    def at(age):
        return age-origin+(-3-ray)//2

    def check(tag, age, *args, positions=None):
        got = next(events, None)
        if got is None or (got.tag, got.tick, got.ray, got.args) != (tag, at(age), ray, args):
            raise AssertionError((got, tag, at(age), ray, args))
        if positions is not None and sorted(got.positions) != sorted(positions):
            raise AssertionError((got, positions))

    def read(mode, age, unit, bit):
        nonlocal ray
        check("start", age, mode)
        while samples[at(age), ray] == 2:
            ray -= 2
        raw = samples[at(age), ray]
        side = 1 if raw == 3 else 2
        saved = literal(raw, side)
        check("contact", age, side, saved)
        age += 8*unit
        check("long", age, saved ^ (bit == 1))
        if bit != 1:
            age += 2*unit
        check("read", age, saved ^ (bit is not None), bit)
        return age

    n, tape, extra = 0, word, False
    for index in range(len(trial.commands)):
        slot = index % len(program.rules)
        unit = p*8**n
        if extra:
            age = read("main", 12*(unit//8), unit, None)
            check("signal", age, slot, None)
            check("command", age, slot, None)
            if index+1 != len(trial.commands):
                raise AssertionError("Read after stop")
            break
        bit = int(tape[0]) if tape else 0
        extra = not tape
        age = read("main", unit*(body(tape)+2), unit, bit)
        check("signal", age, slot, bit)
        n += 1
        tape = tape[1:]
        plan = program.rules[slot] if bit == 1 else ""
        if plan:
            u = p*8**n
            q = u*8**len(tape)
            entry = u*(body(tape)+2)
            if age != entry:
                raise AssertionError("Survey entry")
            for i, char in enumerate(tape+"0"):
                age = read("first" if i == 0 else "survey", age, u*8**i, int(char))
            age = read("survey", age, 8*q, None)
            charge = 32*(entry-u-92*q)
            check("survey", 92*q, positions=(512*q, charge, 0))
            turns = n+len(tape)-1
            tape += plan
            f, v = 8*u*(body(tape)+1), q//8
            age = 4*f
            check("capture", age, positions=(196*f, 392*v, 0))
            for _ in range(turns):
                f *= 8
                v //= 8
                age = 4*f
                check("lift", age, positions=(196*f, 392*v, 0))
            for _ in range(n+turns+1):
                f //= 8
                age += 28*f+49*v
                v *= 8
                check("drop", age, positions=(196*f, 392*v, 0))
            age += 4*f+v+7*p
            n += turns+2
            if age != p*8**n*(body(tape)+2) or 64*v != 8*p*8**n:
                raise AssertionError("Return to the deeper opening")
            check("return", age, positions=(64*v, 0, 0))
        check("command", age, slot, bit, positions=(8*p*8**n, 0, 0))
    if next(events, None) is not None:
        raise AssertionError("Trailing activity")


def verify(program, word, trial, backend="auto"):
    """Check every pair read against an independent Rule 30 light cone."""
    validate(program, word, trial)
    samples = trial.strip.samples
    name, answers = sample(trial.strip.row, [(t, i, 2) for t, i, _ in samples], backend)
    for (t, site, bits), found in zip(samples, answers, strict=True):
        if found != bits:
            raise AssertionError(("pair", t, site, bits, found))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=2)
    parser.add_argument("--limit", type=int, default=25_000_000)
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    trial = observe(encode(program, args.word, args.backend), len(program.rules),
                    len(header(program)), args.events, args.single, args.limit)
    validate(program, args.word, trial)
    for e in trial.events:
        if e.tag in ("signal", "survey", "capture", "lift", "drop", "return", "command"):
            print(e)
    print("sampled pairs", len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(program, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
