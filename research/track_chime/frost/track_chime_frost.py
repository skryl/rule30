"""Run the one-bit network and an unedited Rule 30 suffix."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from research.general.rule30.rule30 import Program
from research.track_chime.cone.track_chime_cone import JOBS
from research.track.origin.track_origin import initial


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
        return self.tick-(-self.ray)//2


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_frost.cpp"), "-o", str(path)], check=True)


def replay(executable, count=2, backend="auto", pins=False, flight=False):
    if not 1 <= count <= 3:
        raise ValueError("choose 1 to 3 visits")
    request = []
    for rule, tape in JOBS:
        # Bit 105 is ray zero. The literal starts at site 15.
        layout = Program((rule,))
        data = initial(layout, "").data+"0"+tape[::-1] if pins else initial(layout, tape).data
        if len(data) != 6+int(pins):
            raise ValueError("expected one data and one rule bit")
        low, high = 0, int(data[::-1], 2) << (105+15-64)
        request.append(f"{low} {high} {rule}" if pins else f"{low} {high} {tape} {rule}")
    command = [str(executable), backend, str(count)]
    if pins:
        command.append("--pins")
    if flight:
        command.append("--flight")
    reply = run(command, input="\n".join(request)+"\n",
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
    parser.add_argument("--pins", action="store_true", help="read input from raw sites only")
    parser.add_argument("--flight", action="store_true", help="drive writers on physical 11 breaks and verify both one-bit diagnostics")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        path = Path(d)/"frost"
        compile_runner(path)
        mode, records = replay(path, args.count, args.backend, args.pins, args.flight)
        print(mode)
        for job, row in zip(JOBS, records):
            print(job, "".join(r.symbol for r in row))
            for r in row:
                print(r.tick, r.ray, r.tag, r.symbol, f"{r.raw:02b}", receipt(r))
                if args.flight:
                    print("   broken 11 at", r.tick + 8, "rear" if r.ray % 2 == 0 else "front")
