"""Synchronized Bell receiver. All three heads live on a single row.

The Python model skips blank-record intervals by their proved lengths.
For a literal one-cell implementation with no clock lookup, use --raw.
The native replay is bounded independently of the receiver.
"""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from research.compass.ring import compass_ring as ring
from research.compass_bell.overview.compass_bell import Target, encode_program, launch
from research.compass_bell.duet.compass_bell_duet import EXAMPLE, cadence, extra, scale, upper
from research.general.rule30.rule30 import Program, words
from research.watch_head.pilot.watch_head_pilot import DISPLAY, TAIL


@dataclass(frozen=True)
class Visit:
    strobe: int
    tick: int
    bit: str | None
    gate: bool


@dataclass(frozen=True)
class Stats:
    reads: int
    farthest: int
    record: int
    timer: int


def sign(i):
    return 12 if i % 2 else 1


def tint(z, end):
    return (64 * scale(z) * sign(end)) % 13


def delay(z, head, end):
    return -6 * (tint(z, end) + sign(head)) % 26


def brake(p, z, end, fresh, bit):
    speed, _ = cadence(p, z, end, fresh, bit)
    return 4096 * scale(z) + speed, 8192 * scale(z)


class Clock:
    """Arithmetic acceleration. Each roll skips to the next deeper record."""

    def __init__(self, p, z, origin):
        self.p, self.z, self.origin = p, z, origin
        self.s, self.timer = origin + 1, 0
        self.modulus = 2 * p.size
        self.head = self.end = 0

    def display(self, wait=0):
        return upper((32 * self.s + 1 + wait) % 26)

    def colour(self):
        return DISPLAY.index(self.display() >> 7 & 31)

    def empty(self, slot, offset):
        return self.colour() == (offset + sign(slot)) % 13

    def roll(self, direction, n=1):
        for _ in range(n):
            span = self.s & -self.s
            self.timer += direction * span
            self.s += span

    def pop(self, direction):
        previous = self.colour()
        while True:
            self.roll(direction)
            now = self.colour()
            if (now - previous) % 13 in (1, 12):
                return
            previous = now

    def scan(self, offset):
        slot = self.head
        while not self.empty(slot, offset):
            self.pop(1)
            slot = (slot + 1) % self.modulus
        self.roll(1, extra(self.z))
        return slot

    def land(self):
        if self.timer > 0:
            raise AssertionError("timer on the wrong side of zero")
        self.s -= self.timer
        self.timer = 0

    def append(self, fresh, bit):
        if self.scan(tint(self.z, self.end)) != self.end:
            raise AssertionError("inconsistent end slot")
        self.roll(1, 6)
        active, period = brake(self.p, self.z, self.end, fresh, bit)
        start = self.s
        self.roll(0)
        n, r = divmod(self.s - start, period)
        if r or not 0 < active < period:
            raise AssertionError("invalid brake interval")
        self.timer -= n * active
        self.roll(0, 4)
        self.land()
        self.end = (self.end + 1) % self.modulus

    def reads(self):
        self.end = self.scan(0)
        self.roll(1, 5)
        self.roll(-1)
        self.land()
        while True:
            offset = tint(self.z, self.end)
            wait = delay(self.z, self.head, self.end)
            strobe = self.s - self.origin
            blank = self.empty(self.head, offset)
            bit = None if blank else str((self.display(wait) >> 15) & 1)
            gate = bool((self.display(wait + 1) >> 9) & 1)
            yield Visit(strobe, 32 * strobe + wait + 1, bit, gate)
            if blank:
                return
            word = self.p.program.rules[self.head % self.p.size] if bit == "1" else ""
            self.pop(0)
            self.head = (self.head + 1) % self.modulus
            fresh = self.empty(self.head, offset)
            for b in word:
                self.append(fresh, b)
                fresh = False


def replay(p, word, visits=4, z=0):
    if visits < 1 or z < 0:
        raise ValueError("invalid visit count or payload")
    origin = launch(p, z, 0, word)
    observed = list(islice(Clock(p, z, origin).reads(), visits))
    states = p.program.states(word, len(observed) - 1)
    for j, ((phase, tape), row) in enumerate(zip(states, observed, strict=True)):
        end = j + len(tape)
        strobe = (scale(z) << (6 * end + 6)) + launch(p, z, j, tape) + (1 << (6 * j)) - origin
        expect = Visit(strobe, 32 * strobe + delay(z, j, end) + 1, tape[:1] or None,
                       phase == p.mark and tape.startswith("1"))
        if expect != row:
            raise AssertionError((j, row, expect))
    return observed


def build(path):
    source = REPO_ROOT / "tests" / "native" / "compass_bell_sync.cpp"
    run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", str(source), "-o", str(path)],
        check=True)


def native(executable, p, word, visits=4, z=0, limit=150_000_000):
    """Cross-check the fast prediction against synchronized local reads."""
    origin = 32 * launch(p, z, 0, word) + 1
    if not 0 <= z <= 1 << 36 or not 0 < visits < 2**32 or not 0 < limit < 2**60:
        raise ValueError("invalid native replay bounds")
    if origin > limit:
        raise ValueError("installation exceeds native replay budget")
    args = [str(executable), "1010000" + TAIL, str(origin), str(limit), str(p.mark),
            str(z), str(visits), *p.program.rules]
    result = run(args, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(result.stderr.strip())
    *data, report = result.stdout.splitlines()
    rows = []
    for line in data:
        s, t, b, g = line.split()
        rows.append(Visit(int(s), int(t), None if b == "-" else b, bool(int(g))))
    expected = replay(p, word, visits, z)
    if rows != expected:
        raise AssertionError((rows, expected))
    return rows, Stats(*(int(v) for v in report.split()[1:]))


def cones(p, word, z, rows, backend="auto"):
    """Independently check each display and pulse by ordinary light cones."""
    origin = 32 * launch(p, z, 0, word) + 1
    samples = {}
    for row in rows:
        tick = origin + row.tick
        samples[tick - 1, 2, 1] = str(int(row.bit is None))
        samples[tick - 1, 15, 1] = row.bit or "0"
        samples[tick, 9, 1] = str(int(row.gate))
    return ring.verify(ring.BASE, samples, 106, backend)


def check(bound):
    tables = [EXAMPLE, Target(Program(("",)), 0), Target(Program(("011", "", "10")), 2),
              Target(Program(("1", "00", "010", "0", "")), 3)]
    return sum(len(replay(p, word, 10, z)) for p in tables for word in words(bound)
               for z in (0, 8, encode_program(p)))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--rules", default="1,,,")
    cli.add_argument("--mark", type=int, default=1)
    cli.add_argument("--word", default="1")
    cli.add_argument("--visits", type=int, default=4)
    cli.add_argument("--packed", action="store_true")
    cli.add_argument("--raw", action="store_true")
    cli.add_argument("--cones", action="store_true")
    cli.add_argument("--limit", type=int, default=150_000_000)
    cli.add_argument("--bound", type=int)
    args = cli.parse_args()
    table = Target(Program(tuple(args.rules.split(","))), args.mark)
    payload = encode_program(table) if args.packed else 0
    if args.bound is not None:
        print(check(args.bound), "arithmetic visits")
    if args.raw or args.cones:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / "sync"
            build(exe)
            log, stats = native(exe, table, args.word, args.visits, payload, args.limit)
            print(stats)
        if args.cones:
            print(cones(table, args.word, payload, log), "display and gate checks")
    else:
        log = replay(table, args.word, args.visits, payload)
    for item in log:
        print(item)
