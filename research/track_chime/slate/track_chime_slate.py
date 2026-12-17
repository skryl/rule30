"""Run the four-cell network and an unedited Rule 30 suffix."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from research.track_chime.cone.track_chime_cone import JOBS, seed


ROOT = REPO_ROOT


@dataclass(frozen=True)
class Event:
    tick: int
    ray: int
    tag: int
    raw: int

    @property
    def symbol(self):
        return "E01"[self.tag]

    @property
    def opening(self):
        return self.tick+self.ray+5


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_slate.cpp"), "-o", str(path)], check=True)


def replay(executable, count=2, backend="auto"):
    if not 1 <= count <= 3:
        raise ValueError("choose 1 to 3 visits")
    request = []
    for rule, tape in JOBS:
        _, low, high = seed(rule, tape)
        request.append(f"{low} {high} {tape} {rule}")
    reply = run([str(executable), backend, str(count)], input="\n".join(request)+"\n",
                text=True, stdout=PIPE, check=True).stdout.splitlines()
    result = [[] for _ in JOBS]
    for line in reply[1:]:
        i, v, t, ray, r, a = map(int, line.split())
        if len(result[i]) != v:
            raise RuntimeError("missing visit")
        result[i].append(Event(t, ray, r, a))
    for (rule, tape), events in zip(JOBS, result):
        if len(events) != count:
            raise RuntimeError("incomplete replay")
        for event in events:
            a, b, c, d = (bool(event.raw & bit) for bit in (8, 4, 2, 1))
            if a == (d and b == c):
                raise AssertionError("raw contact failed")
            if event.symbol != (tape[:1] or "E"):
                raise AssertionError("wrong writer label")
            tape = tape[1:]+(rule if event.symbol == "1" else "")
    return reply[0], result


def receipt(event):
    """Expected arrival of a pulse sent west at unit speed by the overlay."""
    return 2*event.tick+event.ray if event.symbol == "E" else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        path = Path(d)/"slate"
        compile_runner(path)
        mode, records = replay(path, args.count, args.backend)
        print(mode)
        for job, row in zip(JOBS, records):
            print(job, "".join(r.symbol for r in row))
            for r in row:
                print(r.tick, r.ray, r.tag, r.symbol, f"{r.raw:04b}", receipt(r))
