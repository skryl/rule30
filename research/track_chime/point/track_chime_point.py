"""Sparse external controller. Only two raw bits are returned per query."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from research.track_chime.flights.track_chime_flights import JOBS, install, pack
from research.track_chime.stencil.track_chime_stencil import ROOT, calibrate, compile_phase
from research.track_chime.twins.track_chime_twins import appointment, classify


def execute(rules, read, commands=6, width=None):
    """The independent controller has no seed or cached answers.

    read(i, n, k, probe) returns only the adjacent pair at command
    number i, logical launch n and copy k. The probe flag is for logs.
    """
    if not rules or commands <= 0 or (width is not None and width < 0):
        raise ValueError("need a rule table, positive command limit and nonnegative width")
    table = tuple((pack(w), 8**len(w)) for w in rules)
    cap = None if width is None else 8**width
    n, unit = 0, 1
    for i in range(commands):
        head = classify(read(i, n, int(cap is not None), False))
        if head == "E":
            return "empty"
        k, factor = table[i % len(table)] if head == "1" else (0, 1)
        n += (4 if head == "1" else 2)*unit
        unit *= 8
        if k:
            if cap is None:
                # A temporary deletion-only walk from the unread suffix.
                j, trial, cap = i+1, n, unit
                while True:
                    b = classify(read(j, trial, 0, True))
                    if b == "E":
                        break
                    trial += (4 if b == "1" else 2)*cap
                    cap *= 8
                    j += 1
            n += k*cap
            cap *= factor
    return "command limit"


@dataclass(frozen=True)
class Sample:
    i: int
    launch: int
    attempt: int
    tick: int
    east: int
    pair: str
    probe: bool


class Limit(Exception):
    """Finite raw replay horizon exhausted."""


class Sensors:
    """Advance an exact 128-ray moving band only as far as requested."""
    def __init__(self, orbit, station, seed, until, backend="auto"):
        if seed.right != "0" or seed[15] != 1 or seed.start+len(seed.data) != 16:
            raise ValueError("expected a finite seed ending in a high at site 15")
        self.orbit, self.station, self.until = orbit, station, until
        self.backend = backend
        self.rays = "".join(str(seed[i]) for i in range(-112, 16))
        self.log = []
        self.tick = 0

    def read(self, i, n, k, probe):
        if n+4*(8**i)*k > self.until:
            raise Limit
        q = appointment(self.station(i), k)
        t = n+q.delay
        if t > self.until:
            raise Limit
        if self.log and t <= self.tick:
            raise ArithmeticError("queries must be in chronological order")
        dt = t-self.tick
        if dt:
            request = self.rays+"0"*(2*dt)+f"\n{dt} 0 128\n"
            reply = run([self.orbit, self.backend], input=request, text=True, stdout=PIPE, check=True)
            self.backend, self.rays = reply.stdout.splitlines()
            self.tick = t
        pos = 127-q.depth
        pair = self.rays[pos:pos+2]
        if len(pair) != 2:
            raise ArithmeticError("ray left the replay band")
        self.log.append(Sample(i, n, k, t, t+16-q.depth, pair, probe))
        return pair


def reference(rules, word, log):
    """Post-run check, not available to execute or read."""
    i = 0
    for s in log:
        if s.probe:
            continue
        if i != s.i or classify(s.pair) != (word[:1] or "E"):
            raise ArithmeticError("source and raw branch disagree")
        word = word[1:]+(rules[i % len(rules)] if word[:1] == "1" else "")
        i += 1


def station_table(phase):
    @lru_cache(None)
    def station(i):
        return calibrate(phase, i, i)[0]
    return station


def replay(phase, orbit, until=1 << 18, commands=6, sized=False, backend="auto", jobs=JOBS):
    station = station_table(phase)
    rows = []
    for rules, word in jobs:
        sensors = Sensors(orbit, station, install(word), until, backend)
        try:
            why = execute(rules, sensors.read, commands, len(word) if sized else None)
        except Limit:
            why = "tick limit"
        reference(rules, word, sensors.log)
        rows.append((sensors.log, why))
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sized", action="store_true")
    parser.add_argument("--until", type=int, default=1 << 18)
    parser.add_argument("--commands", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        phase = Path(tmp)/"stencil"
        compile_phase(phase)
        rows = replay(phase, ROOT/"orbit_fast", args.until, args.commands, args.sized, args.backend)
        for job, (samples, status) in zip(JOBS, rows):
            print(job, status)
            for s in samples:
                print(" ", s)
