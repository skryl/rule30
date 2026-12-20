"""Replay the compacting and routing stages on a full bank or at local contact."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.lamp_stop.octave_half import SEED
from research.general.lamp_stop.octave_rank import WORDS
from research.general.lamp_stop.octave_rank_routed import index, seed, stock
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.track.spool import quotient_pace as pace


@dataclass(frozen=True)
class Trace:
    engine: str
    tick: int
    heads: str
    compact: str
    fourth: int
    fifth: int
    toggled: int
    routed: int


def tap(row, tick, *, flip=None, backend="auto"):
    edits = {"head": (0, 8), "rank": (19, -19), "toggle": (20, -21), "fifth": (19, -29)}
    if flip is not None and flip not in edits:
        raise ValueError(f"unknown edit {flip}")
    contact = [(0, 8), (0, -13), (0, -12), (0, -19), (0, -17), (0, -15)]
    writes = [(19, -19), (19, -17), (19, -15), (19, -21), (19, -29), (20, -21), (24, -29)]
    probes = [(tick+t, tick+t+i, 1) for t, i in contact+writes]
    change = None
    if flip is not None:
        t, i = edits[flip]
        change = tick+t, tick+t+i
    engine, bits = sample(row, sorted(probes), backend, flip=change)
    data = dict(zip(sorted(probes), bits, strict=True))
    raw = "".join(data[s] for s in probes)
    if raw[3:6] != "000":
        raise AssertionError("output sites are occupied")
    return Trace(engine, tick, raw[:3], raw[6:9], *map(int, raw[9:]))


@cache
def _clock():
    return tuple(stock())


def local(bits, *, flip=None, backend="auto"):
    """Restrict to the proved 56-cell contact window. All exterior cells are zero."""
    if len(bits) != 5 or set(bits)-set("01"):
        raise ValueError("supply five bits in a,b,c,d,v order")
    a, b, c, d, v = map(int, bits)
    rows = _clock()
    field = rows[(146+68*index(b, c, d, v)) % len(rows)]
    word = (WORDS[a] << 29) | field
    return tap(Row(f"{word:056b}"[::-1], -29), 0, flip=flip, backend=backend)


def whole(code, *, flip=None, backend="auto"):
    """The earliest epoch plus weighted quotient must meet the gate's phase."""
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for the full bank")
    m = pace.age(code)+pace.delay(code)//2
    if not any((m-index(b, c, d, v)) % 1024 == 0
               for b in (0, 1) for c in (0, 1) for d in (0, 1) for v in (0, 1)):
        raise ValueError("bank is misaligned with the three-head clock")
    word = (pace.signal(code) << 193) | (SEED << 29) | seed()
    n = 193+1194+pace.width(code)+2521
    return tap(Row(f"{word:0{n}b}"[::-1], -29), pace.contact(code), flip=flip, backend=backend)


def short(a):
    """A small whole-board instance with b,c,d = 1, v = 0 and a live a."""
    return [(1, not a)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="a,b,c,d,v at contact or a single bit for --whole")
    parser.add_argument("--whole", action="store_true")
    parser.add_argument("--flip", choices=("head", "rank", "toggle", "fifth"))
    args = parser.parse_args()
    if args.whole:
        if args.bits not in ("0", "1"):
            parser.error("--whole takes one bit")
        print(whole(short(int(args.bits)), flip=args.flip))
    else:
        print(local(args.bits, flip=args.flip))
