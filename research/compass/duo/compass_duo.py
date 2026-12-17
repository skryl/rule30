"""Continuous Queue halt test. Three physical origin flags and one pair.

The controller steers the same Axle reads and writes. The alarm reads
only simultaneous physical flags and the adjacent pair. Observation
continues through the final read even if an earlier alarm fires.
"""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from itertools import combinations
from types import SimpleNamespace

from research.compass.axle import compass_axle as axle
from research.compass_queue.overview.compass_queue import body, encode, header
from research.forward.local.forward_local import serial
from research.forward.rhythm.forward_rhythm import literal, select
from research.forward.duet.forward_tandem import Cursor
from research.general.rule30.rule30 import Program


def flash(flags, raw):
    return sum(flags) >= 2 and raw != 2


@dataclass(frozen=True)
class Reading:
    tick: int
    ray: int
    flags: tuple[bool, ...]
    raw: int

    @property
    def lit(self):
        return flash(self.flags, self.raw)


class Control(axle.Control):
    def __init__(self, table):
        super().__init__(table)
        self.charged = True

    def step(self, env, vx, vy, vz, west=False):
        speeds = [0]*3
        for i, v in zip(self.roles, (vx, vy, vz)):
            speeds[i] = v
        env.step(speeds, west)

    def read(self, env, mode):
        env.log("start", mode)
        main = mode == "main"
        moved = False
        while True:
            raw = env.pair()
            side = select(raw)
            if side is not None:
                break
            one = main and not self.charged and not moved
            self.step(env, 0, 0, int(one), True)
            moved = True
        saved = literal(raw, side)
        env.log("contact", side, saved)
        if main:
            if moved and not self.charged:
                self.step(env, -1, 8, 23)
            z = 21 if self.charged else 24
        else:
            z = 105 if mode == "first" else 96
        self.leg(env, 0, -1, 8, z)
        self.exchange()
        bit = literal(env.pair(), side)
        env.log("long", bit)
        if bit != saved:
            value = 1
        else:
            self.leg(env, 0, -32, 32, -96 if main else 96)
            self.exchange()
            bit = literal(env.pair(), side)
            value = 0 if bit != saved else None
        if main:
            self.charged = value == 1
        env.log("read", bit, value)
        return value

    def write(self, env, production):
        value = self.read(env, "first")
        while value is not None:
            value = self.read(env, "survey")
        env.log("survey")
        x, y, z = self.roles
        self.roles = x, z, y
        self.leg(env, 0, -512, -3*(2850+32*body(production)), 49)
        self.leg(env, 1, 49, 3, 0)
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
        self.step(env, -49, 0, 1)
        self.leg(env, 0, -49, 0, 0)
        self.step(env, 64, -392, 191)
        self.leg(env, 1, 64, -392, 192)
        env.fixed()
        env.log("return")


def zero_interval(x, v, c, duration):
    """Inclusive ticks with ceil((x+v*t)/c) equal to zero."""
    if v == 0:
        return (1, duration) if -c < x <= 0 else (1, 0)
    if v > 0:
        lo, hi = (-c-x)//v+1, (-x)//v
    else:
        lo, hi = -((-x)//(-v)), (c-1+x)//(-v)
    return max(1, lo), min(duration, hi)


class Trial:
    """Simulation of sites and bounded remainders, with a separate monitor."""
    def __init__(self, row, size, d, single, limit):
        self.strip = Cursor(row, d)
        self.limit = limit
        self.single = single
        self.ray = -3
        p = self.strip.p
        self.denominator = 784*p
        # Two sites start one unit above zero. The first tick uses 7 and 23.
        # Thus every header tick has exactly one occupied origin.
        if p > limit:
            raise TimeoutError("The header alone exceeds the tick budget")
        self.control = Control(serial(self.strip, size))
        self.site = [1, 0, 1]
        self.part = [self.denominator-8*p, 0, self.denominator-24*p]
        self.events, self.commands, self.readings = [], [], []
        self.speeds = {0, 7, 8, 23, 24}

    def units(self, i):
        return self.site[i]*self.denominator-self.part[i]

    def log(self, tag, *args):
        pos = tuple(self.units(i) for i in self.control.roles)
        e = axle.Event(self.strip.tick, self.ray, pos, tag, args)
        self.events.append(e)
        if tag == "command":
            self.commands.append(e)

    def pair(self):
        return int(self.strip._raw(self.ray, 2)[::-1], 2)

    def even(self, walker, scale):
        return self.part[walker] % (2*scale*self.strip.p) == 0

    def monitor(self):
        flags = tuple(s == 0 for s in self.site)
        if sum(flags) >= 2:
            self.readings.append(Reading(self.strip.tick, self.ray, flags, self.pair()))

    def advance(self, speeds, duration):
        self.strip._elapse(duration)
        for i, v in enumerate(speeds):
            step, self.part[i] = divmod(self.part[i]-v*duration, self.denominator)
            self.site[i] -= step

    def straight(self, speeds, duration):
        if max(map(abs, speeds)) > self.denominator:
            raise AssertionError("Velocity exceeds one")
        if self.strip.tick+duration > self.limit:
            raise TimeoutError("Duo replay would exceed the tick budget")
        self.speeds.update(speeds)
        if self.single or duration == 1:
            for _ in range(duration):
                self.advance(speeds, 1)
                self.monitor()
            return
        # The accelerated simulation covers every tick. The guard can
        # only be true on an intersection of two physical zero intervals.
        intervals = [zero_interval(self.units(i), v, self.denominator, duration)
                     for i, v in enumerate(speeds)]
        inspect = set()
        for (a, b), (x, y) in combinations(intervals, 2):
            inspect.update(range(max(a, x), min(b, y)+1))
        previous = 0
        for t in sorted(inspect):
            self.advance(speeds, t-previous)
            self.monitor()
            previous = t
        self.advance(speeds, duration-previous)

    def step(self, speeds, west=False):
        if west:
            self.ray -= 2
        self.straight(speeds, 1)

    def race(self, target, speeds):
        while self.site[target] or self.part[target]:
            duration = 1
            if not self.single:
                duration, remainder = divmod(-self.units(target), speeds[target])
                if duration <= 0 or remainder:
                    raise AssertionError("No future return")
            self.straight(speeds, duration)

    def fixed(self):
        self.straight([0, 0, 0], 7*self.strip.p)


def observe(row, size, d, bound, single=False, limit=25_000_000):
    if min(size, d, bound) < 1 or d % size:
        raise ValueError("Need positive dimensions and an event bound")
    trial = Trial(row, size, d, single, limit)
    for _ in range(bound):
        if not trial.control.command(trial):
            break
    return trial


def validate(program, word, trial):
    """Audit handoffs, all double-origin ticks and the underlying Axle timings."""
    events = []
    for e in trial.events:
        x, y, z = e.positions
        if e.tag in ("command", "return", "signal"):
            if y or z != (3*x if e.tag == "return" or e.args[1] == 1 else 0):
                raise AssertionError(("main handoff", e))
            e = replace(e, positions=(x, 0, 0))
        elif e.tag == "survey":
            if z <= 0 or z % 3 or y:
                raise AssertionError(("survey charge", e))
            e = replace(e, positions=(x, 0, -z//3))
        events.append(e)
    projected = SimpleNamespace(strip=trial.strip, control=trial.control, events=events,
                                commands=trial.commands)
    axle.validate(program, word, projected)
    expected = [e for e in trial.events if e.tag == "signal" and e.args[1] != 1]
    if [r.tick for r in trial.readings] != [e.tick for e in expected]:
        raise AssertionError("Origin guard on an unexpected tick")
    tape = word
    alerts = iter(trial.readings)
    for e in trial.events:
        if e.tag != "signal":
            continue
        slot, bit = e.args
        if bit != 1:
            r = next(alerts)
            if r.ray != e.ray or sum(r.flags) != 2:
                raise AssertionError(("alarm input", r))
            if bit is None and not r.lit:
                raise AssertionError("Missed the stop")
            if r.lit and tape:
                raise AssertionError("False positive on a genuine command")
        tape = tape[1:]+(program.rules[slot] if bit == 1 else "")
    return projected


def verify(program, word, trial, backend="auto"):
    return axle.verify(program, word, validate(program, word, trial), backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=4)
    parser.add_argument("--limit", type=int, default=25_000_000)
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "avx512", "avx2", "scalar", "python"))
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    trial = observe(encode(program, args.word, args.backend), len(program.rules),
                    len(header(program)), args.events, args.single, args.limit)
    validate(program, args.word, trial)
    for reading in trial.readings:
        print(reading.tick, reading.ray, reading.flags, f"{reading.raw:02b}"[::-1], reading.lit)
    print("commands", len(trial.commands), "tick", trial.strip.tick,
          "sampled pairs", len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(program, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
