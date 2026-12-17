"""A finite list of two-command Queue jobs at one rearming receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.reed.hidden_tile_reed import CHANGES, CLOCK, GUARD, RESET, RESTORED, WIDTH, pulse_wall, seed
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe, gap
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

ACTIVE = 4711
END = 4789
WAIT = gap(4800)
PERIOD = ACTIVE + WAIT
START = -1 - ACTIVE
TAG = f"{0x2A36242:026b}"[::-1]


@lru_cache(maxsize=1)
def _pulse():
    """Read the two moving western cells of the common Reed clock."""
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
    word = binary(word)
    if len(word) % 2:
        word += "0"
    return tuple((int(a), int(b)) for a, b in zip(word[::2], word[1::2]))


def _stage(a, b):
    wall = pulse_wall() >> (WIDTH + START)
    return f"{wall:0{-START}b}"[::-1] + f"{seed(a, b):0{END}b}"[::-1]


def install(word):
    """Pair the input in order, padding an odd length with one zero."""
    start = -22
    data = _stripe(start, END)
    edge = END - WAIT
    for a, b in reversed(_jobs(word)):
        pause = _inverse(data, WAIT, "12" if edge % 2 == 0 else "21")
        mouth = pause + _stripe(edge, -1)
        data = _inverse(mouth, ACTIVE, _pulse()) + _stage(a, b)
        start -= 4*PERIOD
        assert start + len(data) == END
    return Row(data, start, "01", WORDS[0])


def _edit(jobs, change):
    """Return the diagnostic flip and its predicted effect on the reports."""
    if change is None:
        return None, jobs
    i, kind = change
    if not 0 <= i < len(jobs):
        raise ValueError("job index out of range")
    a, b = jobs[i]
    if kind == "first" and a:
        d, j, replacement = 0, 77, (0, b)
    elif kind == "writer" and b:
        d, j, replacement = (6, 2)[a], (72, 71)[a], (a, 0)
    elif kind == "child" and b:
        d, j, replacement = (790, 786)[a], 849, (a, 0)
    else:
        raise ValueError("choose an active first, writer or child contact")
    return (PERIOD*i + d, j), jobs[:i] + (replacement,) + jobs[i+1:]


def _expected(jobs):
    for i, (a, b) in enumerate(jobs):
        t = PERIOD*i
        if a:
            yield from range(t + 275, t + 4098, 14)
        if b:
            yield from range(t + (4346 if a else 4710), t + ACTIVE, 14)


@dataclass(frozen=True)
class Result:
    width: int
    through: int
    stages: int
    reports: tuple[int, ...]
    flip: tuple[int, int] | None
    backend: str


def replay(word, *, extra=68, backend="auto", change=None):
    """Check the entire detector trace, local stage starts and ordinary samples."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    row = install(word)
    jobs = _jobs(word)
    flip, output = _edit(jobs, change)
    horizon = PERIOD*len(jobs) + extra
    windows = [(t, -2, 26) for t in range(horizon + 1)]
    # The separately sampled windows precede any same-tick flip.
    for i in reversed(range(len(jobs) + 1)):
        windows.insert(PERIOD*i, (PERIOD*i, START, END - START))
    name, data = sample(row, windows, backend, flip=flip)
    for i in range(len(jobs) + 1):
        stage = data.pop(PERIOD*i)
        expected = _stage(*jobs[i]) if i < len(jobs) else _stripe(START, END)
        if stage != expected:
            raise AssertionError(("wrong rearmed row", i))
    hits = tuple(i for i, w in enumerate(data) if w == TAG)
    if hits != tuple(_expected(output)):
        raise AssertionError(("wrong reports", hits))
    for i, (a, b) in enumerate(jobs):
        if change is None or change[0] != i:
            if data[PERIOD*i + 700][2] != str(a) or data[PERIOD*i + 4701][2] != str(b):
                raise AssertionError(("wrong physical memory", i))
    return Result(len(row.data), horizon, len(jobs), hits, flip, name)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="01111000")
    p.add_argument("--extra", type=int, default=68)
    p.add_argument("--backend", default="auto")
    p.add_argument("--flip", nargs=2, metavar=("JOB", "CONTACT"))
    args = p.parse_args()
    edit = (int(args.flip[0]), args.flip[1]) if args.flip else None
    result = replay(args.word, extra=args.extra, backend=args.backend, change=edit)
    print(f"{result.stages} jobs, {result.width} cells, through tick {result.through}")
    print(f"{len(result.reports)} reports, flip {result.flip}, backend {result.backend}")


if __name__ == "__main__":
    main()
