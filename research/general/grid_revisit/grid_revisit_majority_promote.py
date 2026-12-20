"""A fresh operand and the two live low bits of the signed counter.

Loads a single blank-exterior row and observes the first marked
15-cell addition result. No data-dependent preparation beyond pin writes.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_majority_signed as s
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def fresh(m):
    return -215-168*m


def date(m, r):
    return 168*(m+1)+24*r


def pos(r, i):
    return 24*r-41-i


@dataclass(frozen=True)
class Layout:
    program: str
    template: str
    pins: tuple[int, ...]

    def load(self, bits: str, operand: int) -> Row:
        if len(binary(bits)) != len(self.program) or operand not in (0, 1):
            raise ValueError("one bit per command and one fresh operand required")
        start = fresh(len(self.program))-8
        data = bytearray(self.template, "ascii")
        for site, digit in zip(self.pins, bits.encode()+bytes([48+operand]), strict=True):
            data[site-start] = digit
        return Row(data.decode(), start)


@lru_cache(maxsize=16)
def layout(program: str) -> Layout:
    m = len(program)
    if set(program)-s.CODES.keys():
        raise ValueError("unknown command")
    raw = s.HEADER+"".join(s.record(cmd, 0) for cmd in program)+s.field("1101100101")
    width = 248+246*m
    if len(raw) != width:
        raise RuntimeError("inconsistent record lengths")
    x = int(raw[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    template = f"{1683:015b}{x % (1 << width):0{width}b}"
    pins = tuple(s.pin(program, j) for j in range(m))+(fresh(m),)
    if any(template[site-fresh(m)+8] != "0" for site in pins):
        raise RuntimeError("nonzero template pin")
    return Layout(program, template, pins)


@dataclass(frozen=True)
class Result:
    quotient: int
    tick: int
    marked_site: int
    high: int
    low: int
    sum_high: int
    sum_low: int
    carry: int

    @property
    def before(self):
        return 4*self.quotient+2*self.high+self.low

    @property
    def after(self):
        return 4*(self.quotient+self.carry)+2*self.sum_high+self.sum_low


def observe(row: Row, m: int, *, backend="auto"):
    """Read the first marked sample without access to the operands or the count."""
    if m < 0:
        raise ValueError("negative length")
    # Each command increases the count by at most two, so N // 4 <= m // 2.
    samples = ((date(m, r), pos(r, 14), 15) for r in range(m//2+1))
    engine, words = sample(row, samples, backend)
    for r, word in enumerate(words):
        rays = word[::-1]
        if rays[3] == "1":
            return engine, Result(r, date(m, r), pos(r, 3),
                                  *(int(rays[i]) for i in (0, 4, 10, 6, 14)))
    raise RuntimeError("no marked addition result")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("program", nargs="?", default="AOOO")
    ap.add_argument("bits", nargs="?", default="1000")
    ap.add_argument("operand", nargs="?", type=int, choices=(0, 1), default=1)
    ap.add_argument("--backend", default="auto")
    opt = ap.parse_args()
    row = layout(opt.program).load(opt.bits, opt.operand)
    engine, r = observe(row, len(opt.program), backend=opt.backend)
    want = list(s.expected(opt.program, opt.bits))[-1]
    if (r.before, r.after) != (want, want+opt.operand):
        raise RuntimeError("addition mismatch")
    print("runner", engine, "sites", len(row.data))
    print(r)
    print(r.before, "+", opt.operand, "=", r.after)


if __name__ == "__main__":
    main()
