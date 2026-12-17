"""Reproduce the one-cell choices on two autonomous site-3 receivers."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re
from subprocess import run

from research.quick_stop.overview.quick_stop import cover
from research.quick_stop.free.quick_stop_free import install, raw, verify
from research.general.orbits.orbits import sample

ROOT = REPO_ROOT


@dataclass(frozen=True)
class Choice:
    site: int
    misses: int
    delay: int

    @property
    def date(self):
        return 11*(self.misses+self.delay)+10


@dataclass(frozen=True)
class Board:
    plain: int
    settle: int
    label: int
    choices: tuple[Choice, ...]

    def initial(self, i=None):
        if i is None:
            return self.plain
        if not 0 <= i < len(self.choices):
            raise ValueError("invalid choice index")
        return self.plain ^ (1 << (self.choices[i].site-1))


@lru_cache(None)
def board(n=67):
    """Load literal certificate data, keeping delays out of the initial row."""
    if n not in (63, 67):
        raise ValueError("select board 63 or 67")
    text = (ROOT/"Rule30"/"QuickStopChordData.lean").read_text()

    def number(key):
        match = re.search(rf"def {key} .*?\n  if b then (\w+) else (\w+)", text)
        return int(match.group(1 if n == 67 else 2), 0)

    a = number("chart")
    choices = tuple(Choice(d & 4095, (d >> 12) & 2047, 2+(d >> 23))
                    for d in ((a >> (24*i)) & 0xffffff for i in range(n)))
    return Board(number("plain"), number("settle"), number("label"), choices)


def replay(n=67, i=None, backend="auto"):
    b = board(n)
    seed = install(b.initial(i))
    # Hold the replay horizon fixed across the entire board.
    result = verify(*raw(seed, b.settle+10, backend))
    if i is None:
        assert result.stop is None
        _, frames = sample(seed, [(11*b.settle, 1, 35)], backend)
        stable = sorted(cover(False)[0][1])
        assert int(frames[0][::-1], 2) == stable[b.label]
    else:
        c = b.choices[i]
        assert (result.launch, result.delay, result.stop) == (c.misses, c.delay, c.date)
    return result


def check_search(text):
    """Only consume complete search output after the compiled run finishes."""
    lines = iter(text.splitlines())
    engine = next(lines)
    for size in (48, 63, 67):
        score, result, seed = map(lambda s: int(s, 0), next(lines).split())
        found = tuple(Choice(*map(int, next(lines).split())) for _ in range(size))
        assert next(lines) == f"end {size}"
        assert result == 0
        if size == 48:
            assert score == 439
        else:
            assert board(size).plain == seed
            assert board(size).choices == found
    assert next(lines, None) is None
    return engine


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, nargs="?", help="zero-based choice, omit for baseline")
    parser.add_argument("--board", choices=(63, 67), default=67, type=int)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--search", action="store_true", help="regenerate both certificates")
    args = parser.parse_args()
    if args.search:
        output = run([ROOT/"chord_search", args.backend], text=True, check=True, capture_output=True)
        print(check_search(output.stdout), "recovered both rows and all 130 choices")
    print(replay(args.board, args.index, args.backend))
