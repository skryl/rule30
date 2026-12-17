"""Compare generated marks with independent late bits in an ordinary Rule 30 orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.reed.hidden_tile_reed import CHANGES, CLOCK, GUARD, RESET, RESTORED, WIDTH, pulse_wall, seed
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe, gap
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

ACTIVE = 4849
END = 4989
WAIT = gap(5000)
PERIOD = ACTIVE + WAIT
START = -1 - ACTIVE
TAG = f"{0x1A15:013b}"[::-1]


@lru_cache(maxsize=1)
def _pulse():
    """The common column pairs depend only on the two fixed pulses."""
    a = CLOCK * ((1 << RESET) - 1) // ((1 << 14) - 1)
    a |= (CHANGES << RESET) | (CLOCK << RESTORED)
    b = GUARD << RESET
    columns = []
    for _ in range(ACTIVE + 1):
        columns.append(a)
        turn = (a >> 1) | (((a >> RESTORED) & 1) << (RESTORED + 13))
        a, b = turn ^ (a | b), a
    pairs = []
    for t in range(ACTIVE):
        k = t if t < RESTORED else RESTORED + (t - RESTORED) % 14
        lo = (columns[ACTIVE - t] >> k) & 1
        hi = (columns[ACTIVE - 1 - t] >> k) & 1
        pairs.append(str(lo + 2*hi))
    return "".join(pairs)


def _jobs(word):
    word = binary(word) + "0" * (-len(word) % 3)
    return tuple(tuple(map(int, word[i:i+3])) for i in range(0, len(word), 3))


def _stage(a, b):
    wall = pulse_wall() >> (WIDTH + START)
    return f"{wall:0{-START}b}"[::-1] + f"{seed(a, b):0{END}b}"[::-1]


def install(word):
    """Each triple contains a Queue tape ab and the later operand d."""
    start = -22
    data = _stripe(start, END)
    edge = END - WAIT
    for a, b, d in reversed(_jobs(word)):
        pause = _inverse(data, WAIT, "12" if edge % 2 == 0 else "21")
        mouth = pause + _stripe(edge, -5) + "101" + str(d)
        data = _inverse(mouth, ACTIVE, _pulse()) + _stage(a, b)
        start -= 4*PERIOD
        assert start + len(data) == END
    return Row(data, start, "01", WORDS[0])


def _edits(jobs, changes):
    result, flips = list(jobs), []
    for i, kind in changes:
        if not 0 <= i < len(jobs):
            raise ValueError("job index out of range")
        a, b, d = result[i]
        if kind == "writer" and b:
            t, j, b = (6, 2)[a], (72, 71)[a], 0
        elif kind == "child" and b:
            t, j, b = (790, 786)[a], 849, 0
        elif kind == "late":
            t, j, d = ACTIVE, -2, 1-d
        else:
            raise ValueError("choose an occupied writer or child, or the late operand")
        flips.append((PERIOD*i + t, j))
        result[i] = a, b, d
    return tuple(flips), tuple(result)


@dataclass(frozen=True)
class Result:
    width: int
    through: int
    stages: int
    reports: tuple[int, ...]
    flips: tuple[tuple[int, int], ...]
    backend: str


def replay(word, *, extra=68, backend="auto", changes=()):
    """Check all detector ticks, all rearmed active patches and both operands."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    row = install(word)
    jobs = _jobs(word)
    flips, output = _edits(jobs, changes)
    horizon = PERIOD*len(jobs) + extra
    windows = [(t, -10, 13) for t in range(horizon + 1)]
    for i in reversed(range(len(jobs) + 1)):
        windows.insert(PERIOD*i, (PERIOD*i, START, END - START))
    name, data = sample(row, windows, backend, flips=flips)
    for i in range(len(jobs) + 1):
        stage = data.pop(PERIOD*i)
        expected = _stage(*jobs[i][:2]) if i < len(jobs) else _stripe(START, END)
        if stage != expected:
            raise AssertionError(("wrong rearmed row", i))
    hits = tuple(i for i, w in enumerate(data) if w == TAG)
    expected = []
    for i, (_, b, d) in enumerate(output):
        t = PERIOD*i + ACTIVE
        # The sampler observes a changed cell before any same-tick flip.
        if data[t][8] != str(jobs[i][2]) or data[t][12] != str(b):
            raise AssertionError(("wrong operands", i))
        if data[t+2][12] != str(1-b) or data[t+3][11] != str(b ^ d):
            raise AssertionError(("wrong gate value", i))
        if b != d:
            expected.append(t + 3)
    if hits != tuple(expected):
        raise AssertionError(("wrong reports", hits))
    return Result(len(row.data), horizon, len(jobs), hits, flips, name)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="110011101")
    p.add_argument("--extra", type=int, default=68)
    p.add_argument("--backend", default="auto")
    p.add_argument("--flip", action="append", nargs=2, metavar=("JOB", "CONTACT"), default=[])
    args = p.parse_args()
    edits = tuple((int(i), contact) for i, contact in args.flip)
    result = replay(args.word, extra=args.extra, backend=args.backend, changes=edits)
    print(f"{result.stages} jobs, {result.width} cells, through tick {result.through}")
    print(f"reports {result.reports}, flips {result.flips}, backend {result.backend}")


if __name__ == "__main__":
    main()
