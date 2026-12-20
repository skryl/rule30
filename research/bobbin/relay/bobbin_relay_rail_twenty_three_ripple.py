"""A physical 23-tile carry, speed relay and twenty-ray ripple adder.

Inputs use conventional binary notation. The compiler sees the two
operands and optional initial carry. The only arithmetic during setup
is coordinate calculation and inverse boundary preparation. The orbit
runner samples every sum and carry on ordinary forward Rule 30.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twenty_three_parallel import WORDS
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import cycle
from research.bobbin.relay.bobbin_relay_rail_twin_race import PLUS, PULSE, _Compiler
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

HISTORY = "022102212002"
NEUTRAL = 0xF8BA8
WEST = f"{0x9609D:020b}"[::-1]
RECEIVER = 0x1B7B8


def code(a: int, b: int) -> int:
    """Disjoint operand fields in a tile at its launch tick."""
    return 0xF8B7E ^ (0xD6 if a else 0) ^ (0xDA20 if b else 0)


@lru_cache(maxsize=32)
def _stock(a: str, b: str) -> tuple[int, int]:
    compiler = _Compiler()
    compiler.append(RECEIVER, 17, PULSE[:4])
    compiler.append(PLUS, 713, PULSE*33)
    for u, v in zip(a[::-1], b[::-1], strict=True):
        compiler.append(code(int(u), int(v)), 20, HISTORY)
    turns, phase = divmod(compiler.depth, 12)
    target = masks(HISTORY*turns+HISTORY[:phase])
    for _ in range(compiler.depth+1):
        if compiler.planes == target:
            return compiler.word, compiler.width
        compiler.append(NEUTRAL, 20, "")
    raise RuntimeError("failed to reach the proved exterior")


def install(a: str, b: str, carry: int = 0) -> Row:
    if len(binary(a)) != len(binary(b)) or not a or carry not in (0, 1):
        raise ValueError("expected two nonempty equal-length words and a carry bit")
    word = WORDS[2*int(a[-1])+int(b[-1])]
    head = list(cycle(word, 372))[14+2*carry] & ((1 << 47)-1)
    stock, width = _stock(a[:-1], b[:-1])
    width += 47
    bits = head | (stock << 47)
    return Row(f"{bits:0{width}b}", 1-width, WEST)


@dataclass(frozen=True)
class Trace:
    first_carry: int
    carries: str
    sums: str
    echo: str

    @property
    def result(self) -> str:
        return self.carries[len(self.sums)-1]+self.sums[::-1]


def read(row: Row, size: int, extra: int = 1, *, backend="auto", trial=False):
    """Receive carry j at tick 499+12j. Extra stages add (1,0).

    The optional trial changes ray 46 at tick 1, only after the first
    sample. That run is a causal comparison, separate from normal use.
    """
    if size < 1 or extra < 0:
        raise ValueError("invalid adder length or number of extra stages")
    windows = [(1, -45, 1), (7, -29, 1)]
    for j in range(size+extra):
        windows.append((499+12*j, -277-8*j, 1))
        if j+1 < size+extra:
            windows.append((503+12*j, -279-8*j, 1))
    engine, data = sample(row, windows, backend, flip=(1, -45) if trial else None)
    s = "".join(data[1::2])
    return engine, Trace(int(data[0]), "".join(data[2::2]), s[:size], s[size:])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", default="1111001011001111")
    parser.add_argument("b", nargs="?", default="0011101010110001")
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--extra", type=int, default=8)
    args = parser.parse_args()
    row = install(args.a, args.b, args.carry)
    engine, r = read(row, len(args.a), args.extra)
    print(f"{engine}   patch {len(row.data)}   west period {len(row.left)}")
    print(f"{args.a} + {args.b} + {args.carry} = {r.result}")
    print(f"First carry {r.first_carry} at tick 1")
    print(f"Live carries in time order  {r.carries}")
    print(f"Live sums in time order     {r.sums} {r.echo}")


if __name__ == "__main__":
    main()
