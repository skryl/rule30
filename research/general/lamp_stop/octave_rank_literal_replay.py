"""Replay four successive literal instructions after an ordinary divider contact."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.lamp_stop.octave_half import SEED
from research.general.lamp_stop.octave_rank_literal import WORDS, index, plate, stock
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.track.spool import quotient_pace as pace


@dataclass(frozen=True)
class Trace:
    engine: str
    contact: int
    first: str
    next: str
    parity: int
    answer: int


def tap(row, t, *, flip=False, backend="auto"):
    probes = [(t+r, t+r-31, size) for r, size in ((24, 4), (26, 4), (28, 1))]
    edit = (t, t+8) if flip else None
    engine, (first, second, answer) = sample(row, probes, backend, flip=edit)
    return Trace(engine, t, first, second, int(second[0]), int(answer))


@cache
def _states():
    return tuple(stock())


def local(a, d, v, w, *, flip=False, backend="auto"):
    """Check the 58-cell guaranteed contact window independently of the rest."""
    rows = _states()
    start = rows[(146+68*index(d, v, w)) % len(rows)] | (WORDS[a] << 31)
    return tap(Row(f"{start:058b}"[::-1], -31), 0, flip=flip, backend=backend)


def whole(a, *, flip=False, backend="auto"):
    """A short full bank with d=0, v=w=1, one independently variable a."""
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for whole bank")
    code = [(1, not a), (208, True)]
    assert pace.age(code) % 2048 == index(0, 1, 1) % 2048
    word = (pace.signal(code) << 195) | (SEED << 31) | plate()
    n = 195+1194+pace.width(code)+2521
    return tap(Row(f"{word:0{n}b}"[::-1], -31), pace.contact(code), flip=flip, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="a,d,v,w at contact or one bit for --whole")
    parser.add_argument("--whole", action="store_true")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    if len(args.bits) != (1 if args.whole else 4) or set(args.bits)-set("01"):
        parser.error("expected a single bit for --whole, four otherwise")
    mode = whole if args.whole else local
    print(mode(*map(int, args.bits), flip=args.flip))
