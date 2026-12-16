"""Run the one-bit network and an unedited Rule 30 suffix."""
from argparse import ArgumentParser
from dataclasses import dataclass
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from rule30 import Program
from track_chime_cone import JOBS
from track_origin import initial


ROOT = Path(__file__).resolve().parent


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
        return self.tick-(-self.ray)//2


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"track_chime_frost.cpp"), "-o", str(path)], check=True)


def replay(executable, count=2, backend="auto"):
    if not 1 <= count <= 3:
        raise ValueError("choose 1 to 3 visits")
    request = []
    for rule, tape in JOBS:
        # Bit 105 is ray zero. The literal starts at site 15.
        data = initial(Program((rule,)), tape).data
        if len(data) != 6:
            raise ValueError("expected one data and one rule bit")
        low, high = 0, int(data[::-1], 2) << (105+15-64)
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
            if not event.raw & (1 << (1-event.ray%2)):
                raise AssertionError("the sampled cell was low")
            if event.ray%2 and event.raw & 2:
                raise AssertionError("the first bit did not pass")
            if event.symbol != (tape[:1] or "E"):
                raise AssertionError("wrong writer label")
            tape = tape[1:]+(rule if event.symbol == "1" else "")
    return reply[0], result


def receipt(event):
    """Expected arrival of a pulse sent west at unit speed by the overlay."""
    return 2*event.opening if event.symbol == "E" else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        path = Path(d)/"frost"
        compile_runner(path)
        mode, records = replay(path, args.count, args.backend)
        print(mode)
        for job, row in zip(JOBS, records):
            print(job, "".join(r.symbol for r in row))
            for r in row:
                print(r.tick, r.ray, r.tag, r.symbol, f"{r.raw:02b}", receipt(r))
