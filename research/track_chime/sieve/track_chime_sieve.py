"""Run the local auxiliary flags on all rays, with a single tail delay."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from research.track_chime.cone.track_chime_cone import JOBS, seed
from research.track_chime.drum.track_chime_drum import Device

ROOT = REPO_ROOT
RIM = 14


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_sieve.cpp"), "-o", str(path)], check=True)


@dataclass(frozen=True)
class Event:
    tick: int
    ray: int
    tag: int

    @property
    def symbol(self):
        return "10E"[self.tag]

    @property
    def opening(self):
        return self.tick+self.ray-RIM


def execute(executable, count, backend, starts=None):
    request = []
    for i, (rule, tape) in enumerate(JOBS):
        _, low, high = seed(rule, tape)
        d, initial = Device.boot(seed(rule, "")[0]*8192, tape)
        first = initial if starts is None else starts[i]
        request.append(f"{low} {high} {first} {d.u} {rule}")
    reply = run([str(executable), backend, str(count)], input="\n".join(request)+"\n",
                text=True, stdout=-1, check=True).stdout.splitlines()
    result = [[] for _ in JOBS]
    for line in reply[1:]:
        i, v, t, ray, r = map(int, line.split())
        if len(result[i]) != v:
            raise RuntimeError("missing visit")
        result[i].append(Event(t, ray, r))
    if any(len(row) != count for row in result):
        raise RuntimeError("incomplete replay")
    return reply[0], result


def replay(executable, count=2, backend="auto"):
    if not 1 <= count <= 3:
        raise ValueError("choose 1 to 3 visits")
    mode, result = execute(executable, count, backend)
    for (rule, tape), events in zip(JOBS, result):
        d, opening = Device.boot(seed(rule, "")[0]*8192, tape)
        ray = RIM
        for event in events:
            if event.opening != opening or event.ray >= ray:
                raise AssertionError("missed causal handoff")
            if event.symbol != (tape[:1] or "E"):
                raise AssertionError("missed phase")
            ray = event.ray
            tape = tape[1:]+(rule if event.symbol == "1" else "")
            spent = d.sample(0)+4*d.q
            d, remaining = d.resume(event.symbol, rule, 0)
            opening += spent+remaining
    return mode, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        path = Path(d)/"sieve"
        compile_runner(path)
        mode, records = replay(path, args.count, args.backend)
        print(mode)
        for job, row in zip(JOBS, records):
            print(job, "".join(r.symbol for r in row))
            for r in row:
                print(r.opening, r.tick, r.ray, r.tag, r.symbol)
