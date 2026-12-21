"""A prepared selector and an arbitrary number of independent physical masks."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal import controller

START = 994
PAD = 996
PIN = 1456


@lru_cache(maxsize=16)
def _base(count: int) -> str:
    # Everything west of this cut is outside all queried causal cones.
    c = controller("1?")
    if c.width != PIN or c.depth != START:
        raise ArithmeticError("unexpected timing")
    c.append(3, 2*count+3, "")
    return f"{c.word:0{c.width}b}"


def load(bits: str, selector: int, extra: int = 0) -> Row:
    """A finite crop of the common infinite initializer used by the proof."""
    if set(bits)-set("01") or selector not in (0, 1) or extra < 0:
        raise ValueError("expected binary data and selector and nonnegative extra")
    count = PAD+len(bits)+extra+1
    start = -3-2*count
    text = bytearray(_base(count), "ascii")
    for i, v in enumerate(bits):
        if v == "1":
            text[-4-2*(PAD+i)-start] ^= 1
    return Row(text.decode("ascii")+str(selector), start, "0", "0")


@dataclass(frozen=True)
class Live:
    engine: str
    first: int | None
    observed: str
    parallel: str


def replay(bits: str, selector: int, extra: int = 0, backend="auto") -> Live:
    """Follow the fixed left-moving probe and the adjacent pulse from startup."""
    board = load(bits, selector, extra)
    last = 2*PAD+len(bits)+extra
    engine, cells = sample(board, [(t, 2*START-t, 2) for t in range(last+1)], backend)
    rail = "".join(x[0] for x in cells)
    p = rail.find("0"*PAD+"1")
    return Live(engine, None if p < 0 else p+PAD, rail[2*PAD:],
                "".join(x[1] for x in cells[2*PAD:]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0001001")
    args = parser.parse_args()
    x = replay(args.bits, 0)
    y = replay(args.bits, 1)
    print(f"{x.engine}  first completed pattern at {x.first}")
    print(f"literal slots   {args.bits}")
    print(f"side probe      {x.observed}")
    print(f"selector 0      {x.parallel}")
    print(f"selector 1      {y.parallel}")
    print("different       "+"".join(str(int(a != b)) for a, b in zip(x.parallel, y.parallel)))


if __name__ == "__main__":
    main()
