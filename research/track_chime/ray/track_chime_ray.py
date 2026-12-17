"""Follow a single causal cursor on each of four exact Rule 30 orbits."""
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import Popen, PIPE
from tempfile import TemporaryDirectory

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit
from research.track_chime.cone.track_chime_cone import JOBS, _lines, compile_runner, seed


@dataclass(frozen=True)
class Reading:
    index: int
    start: int
    wait: int
    ray: int
    sample: int
    bits: str

    @property
    def symbol(self):
        a, b, d = self.bits
        return "E" if a != d else "1" if a == b else "0"


def listen(phase, trace):
    expected = phase
    for wait, voltage in enumerate(trace):
        if int(voltage) != bit(expected):
            return wait, phase
        phase = (phase-1) % 143
        expected = (expected+39) % 143
    raise ArithmeticError("cursor left replay band")


def replay(executable, count=2, backend="auto"):
    if not 1 <= count <= 3:
        raise ValueError("choose 1 to 3 commands")
    seeds = [seed(*job) for job in JOBS]
    records = [[] for _ in JOBS]
    # Lag indexes the native suffix, representing the cursor's actual
    # position x=t-1-lag. Steering sees just a phase and a local bit.
    lag = [0 for _ in JOBS]
    carry = [17 for _ in JOBS]
    elapsed = [1+body(tape) for _, tape in JOBS]
    extent = [3*len(tape) for _, tape in JOBS]
    with Popen([str(executable), backend], text=True, stdin=PIPE, stdout=PIPE) as proc:
        name, = _lines(proc, [v for _, a, b in seeds for v in (a, b)], 1)
        for i in range(count):
            q = [p << (3*i+13) for p, _, _ in seeds]
            a = [p*(time+3*(8**i))*4096+70*unit
                 for (p, _, _), time, unit in zip(seeds, elapsed, q)]
            b = [t+18*unit for t, unit in zip(a, q)]
            starts = [t+4*unit for t, unit in zip(a, q)]
            traces = _lines(proc, [-1, *starts, *lag], 4)
            waits = []
            for j, trace in enumerate(traces):
                k, carry[j] = listen(carry[j], trace)
                lag[j] += k
                waits.append(k)
            samples = _lines(proc, [-2, *b, *lag, *q], 4)
            for j, (rule, _) in enumerate(JOBS):
                r = Reading(i, starts[j], waits[j], -1-lag[j], b[j], samples[j])
                records[j].append(r)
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
                print(r.index, r.start, r.wait, r.ray, r.sample, r.bits, r.symbol)
