"""Stationary ten-cell alarm on the unedited Rule 30 countdown board."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_bridge import LINK
from research.hidden_tile.follow.hidden_tile_follow_phase import SPAN, instructions, layers, tick
from research.hidden_tile.overview.hidden_tile import WORDS, _phase
from research.hidden_tile.spark.hidden_tile_spark import install as spark


ALARM = "1110101010"


def _link():
    word = LINK
    for t in (49, 50):
        word = tick(word | ((_phase(0, t) & 3) << 1193)) % (1 << 1193)
    return f"{word:01193b}"[::-1]


@cache
def west():
    return "".join(f"{layers(1)[(4+13*i)%34]:01194b}" for i in range(34))


def _program(u, v):
    # Each pair contributes 18 copies of its two independent slots.
    # Padding fixes both the width and the output phase for every input.
    yield from [0]*9 + [1, 0, 1, 0]
    if len(u) != len(v):
        raise ValueError("the two words must have the same length")
    for x, y in zip(u, v):
        yield from list(instructions(x, y))*18
        yield from [0]*22 + [1, 0]*3


def install(a, b, u="", v="", *, align=False):
    """Build the board directly from input cells and a periodic western stock."""
    if align:
        zeros = "0"*(-len(u) % 26)
        u, v = u+zeros, v+zeros
    pieces = [_link() + spark(a, b, "").data]
    for i, bit in enumerate(_program(u, v)):
        word = layers(bit)[(5+13*i) % 34]
        pieces.append(f"{word:0{SPAN[bit]}b}"[::-1])
    return Row("".join(reversed(pieces)), 161, west(), WORDS[0])


@dataclass(frozen=True)
class Trace:
    backend: str
    hit: int | None
    beats: str
    follow: str


def replay(a, b, u="", v="", *, follow=3, flip=False, backend="auto"):
    """Scan the whole length-based time horizon and replay the raw observations.

    The diagnostic flip, when requested, is applied *after* the first match
    and only on a second run. The original detector scan never flips a cell.
    """
    if follow < 0:
        raise ValueError("negative follow count")
    x = install(a, b, u, v)
    limit = 16+158*len(u)
    engine, hit = first(x, ALARM, 514+2388*limit, backend)
    if hit is not None and (hit < 514 or (hit-514) % 2388):
        raise AssertionError(f"off-clock detector hit at {hit}")
    ticks = limit if hit is None else (hit-514)//2388
    sites = [(514+2388*k, 0, 1) for k in range(ticks+1)]
    if hit is not None:
        sites.extend((hit+1776*m, -612*m, 1) for m in range(1, follow+1))
    elif flip:
        raise ValueError("no first hit to flip")
    _, raw = sample(x, sites, engine, flip=(hit, 0) if flip else None)
    return Trace(engine, hit, "".join(raw[:ticks+1]), "".join(raw[ticks+1:]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "ab":
        parser.add_argument(key, type=int, choices=(0, 1))
    for key in "uv":
        parser.add_argument(key, nargs="?", default="")
    parser.add_argument("--follow", type=int, default=3)
    parser.add_argument("--flip", action="store_true",
                        help="invert site 0 after the first hit in the comparison run")
    args = parser.parse_args()
    trace = replay(args.a, args.b, args.u, args.v, follow=args.follow, flip=args.flip)
    print(trace.backend, "first hit", trace.hit)
    print("stationary register", trace.beats)
    if trace.follow:
        print("after diagnostic flip" if args.flip else "ordinary continuation", trace.follow)
