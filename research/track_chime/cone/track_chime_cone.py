"""Observe the exact two-loss clock schedule on four small CTS rows."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import Popen, PIPE
from tempfile import TemporaryDirectory

from research.compass_queue.overview.compass_queue import body
from research.compass.tally.compass_tally import Board
from research.flare.first.flare_first import bit, packed
from research.general.rule30.rule30 import Program
from research.track_chime.short.track_chime_short import loss
from research.track.origin.track_origin import initial

ROOT = REPO_ROOT
JOBS = (("0", "1"), ("1", "1"), ("0", "0"), ("1", "0"))


def seed(rule, tape):
    raw = initial(Program((rule,)), tape).data
    if len(raw) > 8:
        raise ValueError("input too wide for these 128 rays")
    period = Board(0, raw[1:-1]).P
    west = "".join(str(bit(18+j)) for j in range(-112, 0))
    word = int((west+packed(176, 8)+raw)[::-1], 2)
    return period, word % (1 << 64), word >> 64


def compile_runner(path):
    import os
    from subprocess import run
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_cone.cpp"), "-o", str(path)], check=True)


@dataclass(frozen=True)
class Reading:
    index: int
    first: int
    second: int
    a: int
    b: int
    edited: int

    @property
    def symbol(self):
        return "E" if self.a > self.b else "1" if self.a == self.b else "0"


def _lines(proc, request, n):
    print(*request, file=proc.stdin, flush=True)
    replies = [proc.stdout.readline().strip() for _ in range(n)]
    if not all(replies):
        raise RuntimeError("incomplete clock trace")
    return replies


def replay(executable, count=2, backend="auto"):
    if not 1 <= count <= 3:
        raise ValueError("choose 1 to 3 commands")
    seeds = [seed(*job) for job in JOBS]
    records = [[] for _ in JOBS]
    elapsed = [1+body(tape) for _, tape in JOBS]
    extent = [3*len(tape) for _, tape in JOBS]
    with Popen([str(executable), backend], text=True, stdin=PIPE, stdout=PIPE) as proc:
        name, = _lines(proc, [v for _, a, b in seeds for v in (a, b)], 1)
        for i in range(count):
            q = [p << (3*i+13) for p, _, _ in seeds]
            a = [p*(time+3*(8**i))*4096+70*unit
                 for (p, _, _), time, unit in zip(seeds, elapsed, q)]
            b = [t+18*unit for t, unit in zip(a, q)]
            primary = _lines(proc, [1, *a], 8)
            secondary = _lines(proc, [0, *b], 8)
            for j, (rule, _) in enumerate(JOBS):
                before, partner = primary[j], secondary[j]
                after = secondary[j+4]
                if any(len(s) != 96 for s in (before, partner, after)):
                    raise ArithmeticError("wrong trace length")
                x, y, z = loss(before), loss(partner), loss(after)
                if max(x, y) >= 96:
                    raise ArithmeticError("clock prefix exceeded replay width")
                r = Reading(i, a[j], b[j], x, y, z)
                records[j].append(r)
                if partner[:x] != after[:x] or partner[x] == after[x]:
                    raise AssertionError("wrong first change")
                if (z < y, z > y, z == y) != tuple(r.symbol == s for s in "01E"):
                    raise AssertionError("wrong intervention response")
                if r.symbol == "E":
                    elapsed[j] += 7*(8**i)
                    extent[j] += 3
                else:
                    out = rule if r.symbol == "1" else ""
                    elapsed[j] += (1 if r.symbol == "1" else 3)*(8**i)+(body(out) << extent[j])
                    extent[j] += 3*len(out)
    if proc.returncode:
        raise RuntimeError("native runner failed")
    for (rule, tape), measured in zip(JOBS, records):
        for r in measured:
            if r.symbol != (tape[:1] or "E"):
                raise AssertionError("wrong source symbol")
            tape = tape[1:]+(rule if tape[:1] == "1" else "")
    return name, records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        binary = Path(d)/"cone"
        compile_runner(binary)
        mode, rows = replay(binary, args.count, args.backend)
        print(mode)
        for job, rs in zip(JOBS, rows):
            print(job, "".join(r.symbol for r in rs))
            for r in rs:
                print(r.index, r.first, r.second, r.a, r.b, r.edited)
