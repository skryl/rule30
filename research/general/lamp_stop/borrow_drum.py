"""Inspect the fixed moving detector continuously, including the entire program."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.borrow import fit
from research.general.lamp_stop.borrow_script import code, parse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CLOCK = ("11", "00", "11")
LEFT = "111101000110110010101110001011010100"
MARKER = "010001110101001101100010111101"


def epoch(jobs):
    n = sum(job.ticks() for job in jobs)
    return n+15+(-n) % 3


def play(jobs, pairs):
    prefix = code(jobs)
    first = prefix+("00",)*(epoch(jobs)-len(prefix))
    return first[:pairs]+tuple(CLOCK[i % 3] for i in range(len(first), pairs))


def install(jobs, g, *, j=0, right="0"):
    n = epoch(jobs)
    west = fit(play(jobs, 18*n))
    return Row(west+f"0{int(bool(g))}", j-len(west), LEFT, right)


@dataclass(frozen=True)
class Trace:
    engine: str
    start: int
    times: tuple[int, ...]
    control: str


def replay(jobs, g=1, *, j=0, right="0", after=15, flip=None, backend="auto"):
    """Change only the live register site after checking tick flip."""
    if after < 0:
        raise ValueError("supply a nonnegative follow-up duration")
    jobs = tuple(jobs)
    row = install(jobs, g, j=j, right=right)
    start = epoch(jobs)
    windows = [(t, j-t-28, 30) for t in range(start+after+1)]
    change = None if flip is None else (flip, j+1-flip)
    engine, observations = sample(row, windows, backend, flip=change)
    times = tuple(t for t, w in enumerate(observations) if w == MARKER)
    return Trace(engine, start, times, "".join(w[-1] for w in observations))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("jobs", nargs="*", type=parse, help="little-endian word or opcode:literal")
    parser.add_argument("--g", type=int, choices=(0, 1), default=1)
    parser.add_argument("--after", type=int, default=15)
    parser.add_argument("--flip", type=int, help="flip the register after checking this tick")
    args = parser.parse_args()
    out = replay(args.jobs, args.g, after=args.after, flip=args.flip)
    print("engine", out.engine, "first clock slot", out.start)
    print("matches", *out.times)
    print("register", out.control[out.start:])
