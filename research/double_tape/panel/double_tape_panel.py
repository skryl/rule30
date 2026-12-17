#!/usr/bin/env python3
"""A geometric trigger drives every digit of an infinite operand."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import aim, digits, scan
from research.double_tape.gapped.double_tape_gapped import stock as stock_run
from research.double_tape.infinite.double_tape_infinite import block, patch
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


def clock(n, k):
    return 4040*n+1+8*k


def slot(n, m):
    return 202+3636*m-8080*n


@cache
def edge(phase):
    """The sixteen upper cells of the quiet row at this running phase."""
    return 1 ^ packed(stock_run(200+11*(1928+phase), 16))


def lower(b, n, k):
    """Exact top 16k cells of the infinite input below the trigger.

    The triangular inverse never reads lower than the requested cells.
    Each call therefore agrees on the overlap with every wider call.
    """
    changed = patch(b)
    width = 16*k
    x = 0
    for i in range(k):
        x = (x << 16) | (changed[i] if i < len(changed) else block(i))
    for r in reversed(range(505*n+1)):
        x = aim(x, width, edge((195+8*r) % 101), 8)
    return evolve(x | (edge(195 % 101) << width), 7) & ((1 << width)-1)


@dataclass(frozen=True)
class Panel:
    """One fixed input. The sampling index n and actual distance m are independent."""

    b: int
    n: int
    m: int

    def __post_init__(self):
        _natural(self.b, self.n, self.m)
        if self.n > self.m:
            raise ValueError("the proof covers endpoints arriving on or after the sample")

    def crop(self, k):
        """Only the exact initial cone needed for the first k stages."""
        _natural(k)
        lo = 200-16*k-8080*self.n
        width = 16*k
        length = 2*clock(self.n, 0)+7
        top = 1 ^ packed(stock_run(200+11*1928, length))
        marker = 2+3636*self.m
        if marker < length:
            assert (top >> marker) & 1
            top ^= 1 << marker
        x = lower(self.b, self.n, k) | (top << width)
        return Row(f"{x:0{width+length}b}"[::-1], start=lo)

    def replay(self, k, *, shorten=False):
        x = self.crop(k)
        bits = packed(x.data)
        if shorten:
            if self.n == self.m:
                raise ValueError("the endpoint already arrives at the sampling time")
            i = slot(self.n, self.n)-x.start
            assert (bits >> i) & 1
            bits ^= 1 << i
        event = evolve(bits, clock(self.n, 0))
        return scan(event, k)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("--digits", type=int)
    parser.add_argument("--shorten", action="store_true")
    args = parser.parse_args()
    x = Panel(args.b, args.n, args.m)
    count = args.digits if args.digits is not None else len(digits(x.b))
    print(x.replay(count, shorten=args.shorten))
