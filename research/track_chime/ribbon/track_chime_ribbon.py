"""Direct striped input, first-change trigger and calibrated pair reader.

Only the adjacent pair and startup station count reach the external
Point controller. The finite replay gathers its station data in the
same forward pass as the actual command contacts.
"""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass, field
import os
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from research.general.rule30.rule30 import Row
from research.track_chime.flights.track_chime_flights import JOBS, pack
from research.track_chime.point.track_chime_point import Limit, Sample, execute, reference

ROOT = REPO_ROOT


def install(word):
    n = pack(word)
    if n > 16385:
        raise ValueError("finite replay limited to 16385 input sites")
    return Row("10"*(n//2)+"1", 1-n)


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_ribbon.cpp"), "-o", str(path)], check=True)


@dataclass
class Replay:
    backend: str = ""
    wake: int | None = None
    epochs: int | None = None
    stations: list = field(default_factory=list)
    samples: list = field(default_factory=list)
    status: str = "tick limit"


def scan(exe, initial, rules, until=1 << 18, commands=6, backend="auto"):
    if initial.left != "0" or initial.right != "0" or not initial.data.startswith("1"):
        raise ValueError("need a finite patch beginning at the leftmost high")
    if not 0 <= until <= 1 << 30:
        raise ValueError("horizon outside replay budget")
    trace = Replay()
    with Popen([exe, backend], stdin=PIPE, stdout=PIPE, text=True) as runner:
        def exchange(request, expected):
            print(request, file=runner.stdin, flush=True)
            for line in runner.stdout:
                kind, *fields = line.split()
                if kind == "limit":
                    raise Limit
                if kind == "backend":
                    trace.backend, = fields
                elif kind == "station":
                    i, d, h = map(int, fields)
                    if i != len(trace.stations):
                        raise ArithmeticError("skipped a station")
                    trace.stations.append((d, h))
                elif kind == expected:
                    return fields
                else:
                    raise ArithmeticError("unexpected response")
            raise RuntimeError("incomplete replay")

        def read(i, n, k, probe):
            if k != 1 or probe:
                raise ArithmeticError("expected a single second-copy contact")
            if n > until:
                raise Limit
            t, a, raw = exchange(f"{i} {n}", "pair")
            trace.samples.append(Sample(i, n, k, int(t), int(a), raw, probe))
            return raw

        try:
            fields = exchange(f"{initial.start} {initial.data} {until}", "wake")
            trace.wake, trace.epochs = map(int, fields)
            trace.status = execute(rules, read, commands, trace.epochs)
        except Limit:
            pass
        finally:
            runner.stdin.close()
        if runner.wait():
            raise RuntimeError("replay failed")
    return trace


def replay(exe, until=1 << 18, commands=6, backend="auto", jobs=JOBS):
    traces = []
    for rules, word in jobs:
        trace = scan(exe, install(word), rules, until, commands, backend)
        reference(rules, word, trace.samples)
        traces.append(trace)
    return traces


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--until", type=int, default=1 << 18)
    parser.add_argument("--commands", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"ribbon"
        compile_runner(exe)
        for job, trace in zip(JOBS, replay(exe, args.until, args.commands, args.backend)):
            print(job, trace.backend, trace.status, "wake", trace.wake, "epochs", trace.epochs)
            print(" stations", trace.stations)
            for sample in trace.samples:
                print(" ", sample)
