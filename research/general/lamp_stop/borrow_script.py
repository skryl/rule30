"""Delayed or immediate serial arithmetic with all 16 Boolean commands."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop import borrow
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary

BASE = (
    7168, 12352, 13872, 10240, 8224, 16067, 64, 8880,
    12976, 12352, 11971, 4128, 13824, 1856, 16128, 11264,
)


@dataclass(frozen=True)
class Sub:
    bits: str

    def code(self):
        return borrow.program(binary(self.bits))

    def ticks(self):
        return 3*len(self.bits)


@dataclass(frozen=True)
class Op:
    k: int
    q: int

    def __post_init__(self):
        if self.k not in range(16) or self.q not in (0, 1):
            raise ValueError("expected a four-bit opcode and a literal bit")

    def mask(self):
        if self.k in (5, 10):
            return 60
        return 36 if self.k in (6, 9) else 4

    def plate(self):
        return BASE[self.k] | (self.mask() if self.q else 0)

    def code(self):
        p = self.plate()
        for _ in range(7):
            yield f"{p & 3:02b}"
            p = (p >> 2) ^ (p | (p >> 1))

    def ticks(self):
        return 7


def code(jobs):
    return tuple(pair for job in jobs for pair in job.code())


def load(jobs, g, delay):
    west = borrow.fit(code(jobs))
    if delay is None:
        return Row(west+f"0{int(bool(g))}", -len(west)), 0, 0
    from research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_route import (
        J, date, install,
    )
    return install(delay, g, west), date(delay), J+date(delay)


@dataclass(frozen=True)
class Trace:
    engine: str
    contact: int
    site: int
    incoming: tuple[str, ...]
    plates: tuple[int, ...]
    states: tuple[str, ...]
    answers: tuple[str, ...]


def replay(jobs, g=1, *, delay=None, flip_control=None, flip_literal=None, backend="auto"):
    """Both optional edits use zero-based job indices and occur after sampling."""
    if delay is not None and (backend == "python" or (backend == "auto" and not EXE.is_file())):
        raise RuntimeError("build orbit_fast for the full delayed board")
    jobs = tuple(jobs)
    if flip_control is not None and flip_control not in range(len(jobs)):
        raise ValueError("invalid control edit")
    if flip_literal is not None and (
        flip_literal not in range(len(jobs)) or not isinstance(jobs[flip_literal], Op)
    ):
        raise ValueError("literal edits require a Boolean instruction")
    row, contact, j = load(jobs, g, delay)
    probes, edits, groups = [], [], []
    t = 0
    for i, job in enumerate(jobs):
        p = j-t
        if i == flip_control:
            edits.append((contact+t, p+1))
        if i == flip_literal:
            edits.extend((contact+t, p-1-r) for r in range(14) if job.mask() >> r & 1)
        state = len(probes)
        probes.append((contact+t, p, 2))
        if isinstance(job, Op):
            probes.append((contact+t, p-14, 14))
        start = len(probes)
        for _ in range(job.ticks()):
            probes.append((contact+t, j-t-2, 4))
            t += 1
        groups.append((state, start, len(probes)))
    probes.append((contact+t, j-t, 2))
    engine, samples = sample(row, probes, backend, flips=edits)
    states, inputs, plates, answers = [], [], [], []
    for job, (state, start, end) in zip(jobs, groups):
        states.append(samples[state])
        inputs.extend(s[:2] for s in samples[start:end])
        if isinstance(job, Op):
            plates.append(int(samples[state+1], 2))
        else:
            answers.append("".join(s[3] for s in samples[start+1:end:3]))
    states.append(samples[-1])
    return Trace(engine, contact, j, tuple(inputs), tuple(plates), tuple(states), tuple(answers))


def parse(word):
    if ":" in word:
        k, q = word.split(":")
        return Op(int(k), int(q))
    return Sub(binary(word))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("jobs", nargs="+", type=parse, help="little-endian word or opcode:literal")
    parser.add_argument("--delay", type=int, help="use the delayed board at this nonnegative index")
    parser.add_argument("--g", type=int, choices=(0, 1), default=1)
    parser.add_argument("--flip-control", type=int)
    parser.add_argument("--flip-literal", type=int)
    args = parser.parse_args()
    r = replay(args.jobs, args.g, delay=args.delay, flip_control=args.flip_control,
               flip_literal=args.flip_literal)
    print("engine", r.engine, "contact", r.contact, "site", r.site)
    print("states", *r.states)
    print("answers", *r.answers)
    print("plates", *r.plates)
