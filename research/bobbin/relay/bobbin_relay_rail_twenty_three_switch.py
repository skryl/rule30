"""Certify a same-background single-cell switch by finding a first alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay import bobbin_relay_rail_twenty_three_watch as watch
from research.general.rule30.rule30 import Row


def gap(k: int, data: str, length: int) -> Row:
    """Clear length clock sites, beginning at site 46k+3, preserving tail phase."""
    if k < 0 or length < 0:
        raise ValueError("negative gap parameter")
    x = watch.clip(k, data)
    cut = (46*k+3+length) % 299
    return Row(x.data+"0"*length, x.start, watch.WEST, watch.EAST[cut:]+watch.EAST[:cut])


def position(k: int) -> int:
    """First possible control, the first clock high at or after 46k+3."""
    if k < 0:
        raise ValueError("negative cycle count")
    start = 46*k+3
    return next(i for i in range(start, start+299) if watch.EAST[i % 299] == "1")


@dataclass(frozen=True)
class Witness:
    engine: str
    site: int
    first: int
    window: str
    bit: int
    phase: int


def probe(k: int, data: str, i: int, through: int, *, backend="auto"):
    """A hit certifies the exact least triggering gap. A timeout is inconclusive.

    Every shorter gap contains only zeros, hence the silent array itself.
    The general Lean proof allows a larger gap if this quick attempt fails.
    """
    j = position(k)
    x = gap(k, data, j+1-(46*k+3))
    engine, raw = watch.windows(x, i, through, backend=backend)
    initial = int(data[i]) if i < len(data) else 0
    for t, view in enumerate(raw):
        bit, phase = watch.decode(view)
        if (bit, phase) != (initial ^ (t//23 % 2), t % 23):
            raise AssertionError("wrong clock history or decoded phase")
        if watch.alarm(view):
            if t <= 23*k:
                raise AssertionError("premature alarm")
            return Witness(engine, j, t, f"{view:09b}", bit, phase)
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="010")
    parser.add_argument("--cycles", type=int, default=5)
    parser.add_argument("--through", type=int, default=1200)
    args = parser.parse_args()
    for i in range(len(args.data)):
        w = probe(args.cycles, args.data, i, args.through)
        print("tile", i, w if w is not None else "inconclusive within scan limit")
