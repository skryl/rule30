"""Externally select Rule 30 commands by changes and joint returns."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass, field
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from research.track_chime.flights.track_chime_flights import JOBS, pack
from research.track_chime.point.track_chime_point import reference
from research.track_chime.ribbon.track_chime_ribbon import install
from research.track_chime.twins.track_chime_twins import classify

ROOT = REPO_ROOT


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_gauge.cpp"), "-o", str(path)], check=True)


@dataclass(frozen=True)
class Contact:
    i: int
    arm: int
    tick: int
    east: int
    pair: str
    recent: int
    probe: bool = False
    west: int | None = None
    held: int | None = None


@dataclass
class Replay:
    backend: str = ""
    wake: int | None = None
    marks: list = field(default_factory=list)
    reference: list = field(default_factory=list)
    ready: list = field(default_factory=list)
    samples: list = field(default_factory=list)
    status: str = "command limit"


def scan(exe, initial, rules, until=1 << 18, commands=6, backend="auto", split=False):
    if initial.left != "0" or initial.right != "0" or not initial.data.startswith("1"):
        raise ValueError("need a finite patch beginning at its leftmost high")
    if not 0 <= until <= 1 << 30 or not 0 < commands < 1 << 64:
        raise ValueError("invalid replay budget")
    table = tuple(2*pack(word) for word in rules)
    if not table or max(table) >= 1 << 64:
        raise ValueError("need a nonempty table of 64-bit repetition counts")
    # The full request is supplied before evolution. No dates or
    # station indices are requested by the calling process.
    request = f"{initial.start} {initial.data} {until} {commands} " + " ".join(map(str, table))
    args = [exe, backend] + (["--split"] if split else [])
    result = run(args, input=request, text=True, stdout=PIPE, check=True)
    trace = Replay()
    for line in result.stdout.splitlines():
        kind, *values = line.split()
        if kind == "backend":
            trace.backend, = values
        elif kind == "mark":
            trace.marks.append(tuple(map(int, values)))
        elif kind == "wake":
            trace.wake = int(values[0])
        elif kind == "reference":
            trace.reference.append(int(values[0]))
        elif kind == "ready":
            trace.ready.append(int(values[0]))
        elif kind == "pair":
            s, t, a, raw, j, *extra = values
            west, held = map(int, extra) if split else (int(a)-1, None)
            trace.samples.append(Contact(len(trace.samples), int(s), int(t), int(a), raw, int(j),
                                         west=west, held=held))
            if classify(raw) == "E":
                trace.status = "empty"
        elif kind == "limit":
            trace.status = "tick limit"
        else:
            raise RuntimeError("unexpected output")
    return trace


def replay(exe, until=1 << 18, commands=6, backend="auto", jobs=JOBS, split=False):
    traces = []
    for rules, word in jobs:
        trace = scan(exe, install(word), rules, until, commands, backend, split)
        reference(rules, word, trace.samples)
        traces.append(trace)
    return traces


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--until", type=int, default=1 << 18)
    parser.add_argument("--commands", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--split", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"gauge"
        compile_runner(exe)
        for job, trace in zip(JOBS, replay(exe, args.until, args.commands, args.backend, split=args.split)):
            print(job, trace.backend, trace.status, "wake", trace.wake)
            print(" marks", trace.marks)
            for sample in trace.samples:
                print(" ", sample)
