"""Replay the literal two-stream full adder on one untouched Rule 30 orbit.

Each digit has independent 240- and 268-ray operand fields followed
by a common 152-ray carry field. All are literal time-zero words.
Use orbit_fast for the AVX implementation on supported hardware.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PARTS = ("11111000101000", "11111000101110101000")
LEFT = ("001001011100000", "001001011010000")
RIGHT = ("00010110101000000", "01001010011000000")
RESTORE = "0001010000"
HEAD = (0xF47F, 0xF67F)
WIDTH = 660
TICKS = 444


def field(word: str) -> str:
    """Raw rays in increasing order, first character nearest the head."""
    return "".join(PARTS[int(c)][::-1] for c in word)


@lru_cache(maxsize=4)
def record(a: int, b: int) -> str:
    return field(LEFT[a])+field(RIGHT[b])+field(RESTORE)


def _digits(a: str, b: str) -> str:
    if len(binary(a)) != len(binary(b)):
        raise ValueError("expected equal-length operands")
    return "".join(record(int(x), int(y)) for x, y in zip(a[::-1], b[::-1], strict=True))


def install(a: str, b: str, carry: int = 0, *, period=("0", "0")) -> Row:
    """Both finite and periodic words use conventional binary order."""
    if carry not in (0, 1):
        raise ValueError("expected one initial carry bit")
    west = _digits(*period)
    patch = _digits(a, b)[::-1]+f"{HEAD[carry]:016b}"
    return Row(patch, 1-len(patch), west)


@dataclass(frozen=True)
class Trace:
    carries: str
    sums: str
    transfers: str

    @property
    def result(self) -> str:
        return self.carries[-1]+self.sums[::-1]


def read(row: Row, count: int, *, backend="auto", flip=None):
    """Sample physical sites. An optional diagnostic flip is (tick, site)."""
    if count < 0:
        raise ValueError("negative digit count")
    windows = []
    for i in range(count+1):
        windows.append((TICKS*i+6, -9-216*i, 1))
        if i < count:
            windows.append((TICKS*i+351, -172-216*i, 1))
            windows.append((TICKS*i+426, -211-216*i, 1))
    engine, data = sample(row, windows, backend, flip=flip)
    return engine, Trace("".join(data[::3]), "".join(data[1::3]), "".join(data[2::3]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", default="1111001011001111")
    parser.add_argument("b", nargs="?", default="0011101010110001")
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--period-a", default="0")
    parser.add_argument("--period-b", default="0")
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    row = install(args.a, args.b, args.carry, period=(args.period_a, args.period_b))
    engine, r = read(row, len(args.a)+args.extra)
    print(f"{engine}   patch {len(row.data)}   west period {len(row.left)}")
    print(f"Result at {len(r.sums)} digits plus overflow  {r.result}")
    print(f"Live carries in time order  {r.carries}")
    print(f"Live sums in time order     {r.sums}")
    print(f"Inverted carry contacts     {r.transfers}")


if __name__ == "__main__":
    main()
