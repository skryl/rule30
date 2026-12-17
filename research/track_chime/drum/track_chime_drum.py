"""Drive the single Rule 30 cursor from two relative delay channels."""
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import Popen, PIPE
from tempfile import TemporaryDirectory

from research.track_chime.cone.track_chime_cone import JOBS, _lines, compile_runner, seed
from research.track_chime.ray.track_chime_ray import Reading, listen


@dataclass(frozen=True)
class Device:
    """A complete transfer takes one tick per unit. We batch transfers here."""
    q: int
    u: int

    def write(self, word):
        ticks, u = 0, self.u
        for b in word:
            ticks += (3 if b == "1" else 2)*u
            u *= 8
        return Device(self.q, u), ticks

    @classmethod
    def boot(cls, unit, tape):
        # One fixed delay and one doubling per token of the unary prefix.
        ticks, q = unit, unit
        for _ in tape:
            ticks += q
            q *= 2
        d, winding = cls(q, q).write(tape)
        return d, ticks+winding+75*q

    def sample(self, copy):
        if not 0 <= copy < 128:
            raise ValueError("copy must be 0 to 127")
        return (14+4*copy)*self.q

    def resume(self, symbol, appendant, copy):
        after = (511 if symbol == "1" else 512)-4*copy
        out = appendant if symbol == "1" else "" if symbol == "0" else "0"
        d, winding = Device(8*self.q, self.u).write(out)
        return d, after*self.q+winding


def replay(executable, copies=(0, 0), backend="auto"):
    if not 1 <= len(copies) <= 3:
        raise ValueError("choose 1 to 3 commanded copies")
    seeds = [seed(*job) for job in JOBS]
    booted = [Device.boot(seed(rule, "")[0]*8192, tape) for rule, tape in JOBS]
    devices = [d for d, _ in booted]
    # Only the SIMD wrapper adds up elapsed time to order and batch probes.
    starts = [t for _, t in booted]
    records = [[] for _ in JOBS]
    lag = [0]*len(JOBS)
    carry = [17]*len(JOBS)
    with Popen([str(executable), backend], text=True, stdin=PIPE, stdout=PIPE) as proc:
        name, = _lines(proc, [v for _, a, b in seeds for v in (a, b)], 1)
        for i, copy in enumerate(copies):
            samples = [t+d.sample(copy) for t, d in zip(starts, devices)]
            traces = _lines(proc, [-1, *starts, *lag], 4)
            waits = []
            for j, trace in enumerate(traces):
                k, carry[j] = listen(carry[j], trace)
                lag[j] += k
                waits.append(k)
            q = [d.q for d in devices]
            bits = _lines(proc, [-2, *samples, *lag, *q], 4)
            for j, (rule, _) in enumerate(JOBS):
                r = Reading(i, starts[j], waits[j], -1-lag[j], samples[j], bits[j])
                records[j].append(r)
                devices[j], remaining = devices[j].resume(r.symbol, rule, copy)
                starts[j] = samples[j]+4*q[j]+remaining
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
    parser.add_argument("copies", nargs="*", type=int, default=[127, 0])
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        binary = Path(d)/"drum"
        compile_runner(binary)
        mode, rows = replay(binary, args.copies, args.backend)
        print(mode)
        for job, rs in zip(JOBS, rows):
            print(job, "".join(r.symbol for r in rs))
            for r in rs:
                print(r.index, r.start, r.wait, r.ray, r.sample, r.bits, r.symbol)
