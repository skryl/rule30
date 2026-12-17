"""Two-field Rule 30 register with an exact fixed nine-cell alarm."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

WIDTH = 240
PERIOD = 15
LOW = 0x36AF0130D34BFAC811A5FD658A34BFACB14697F5962
DATA = (0x70C9403411, 0xC7443649E6)
CONTROL = (0x9E8A183, 0x23241221)
ALARM = "000101011"
MARKER = "01100001000100"
OUTPUTS = (("001111001", "000011101"), ("111000111", ALARM))


def tile(d: int, u: int) -> str:
    """Increasing site order, with no dependence between the two fields."""
    if d not in (0, 1) or u not in (0, 1):
        raise ValueError("expected a bit in each field")
    return f"{LOW:0170b}"[::-1]+f"{DATA[u]:040b}"[::-1]+f"{CONTROL[d]:030b}"[::-1]


WALL = tile(0, 0)


def install(program: str, word: str) -> Row:
    pairs = zip(map(int, binary(program)), map(int, binary(word)), strict=True)
    blocks = [tile(d, u) for d, u in pairs]
    return Row("".join(reversed(blocks)), 17-WIDTH*len(blocks), WALL[::-1], WALL)


def phase(p: Program, mark: int, word: str) -> str:
    """Designated instruction column for the original symbols only."""
    if not 0 <= mark < len(p.rules):
        raise ValueError("the program has no such instruction")
    return "".join(str(int(i % len(p.rules) == mark)) for i in range(len(binary(word))))


def cards() -> list[tuple[int, int, int]]:
    """Trace each physical tile through the 15-bit temporal-column graph.

    The common right vertex is a column and its bitwise OR with the
    following column. A column's derivative is the OR of its two
    higher neighbors. Odd parity announces a complementary return.
    """
    found = []
    for d, u in product(range(2), repeat=2):
        a, y = 21674, 32491
        for k, bit in enumerate(reversed(tile(d, u))):
            if y.bit_count() % 2:
                found.append((d, u, WIDTH-1-k))
                break
            c = int(bit)
            out = 0
            for t in range(PERIOD):
                out |= c << t
                c ^= y >> t & 1
            a, y = out, out | a
        else:
            if (a, y) != (21674, 32491):
                raise AssertionError(("incorrect boundary", d, u, a, y))
    return found


@dataclass(frozen=True)
class Visit:
    index: int
    initial: str
    generated: str
    written: str
    output: str

    @property
    def tick(self) -> int:
        return WIDTH*self.index

    @property
    def fires(self) -> bool:
        return self.output == ALARM


def replay(program: str, word: str, backend: str = "auto",
           diagnostic: bool = False) -> tuple[str, list[Visit], int | None]:
    """Run unedited light cones first, then optional one-bit comparisons."""
    x = install(program, word)
    n = len(word)
    slots = ((0, -15, 5), (1, -14, 3), (2, -13, 1), (15, -6, 9))
    length = WIDTH*n+PERIOD
    windows = {(t, -6, 9) for t in range(length+1)}
    windows.update((WIDTH*i+t, j, size) for i in range(n+1) for t, j, size in slots)
    keys = sorted(windows)
    name, values = sample(x, keys, backend)
    data = dict(zip(keys, values, strict=True))
    first = next((t for t in range(length+1) if data[t, -6, 9] == ALARM), None)
    records = []
    for i, (d, u) in enumerate(zip(map(int, program+"0"), map(int, word+"0"), strict=True)):
        t = WIDTH*i
        v = Visit(i, *(data[t+k, j, size] for k, j, size in slots))
        low = int(not u or d)
        expected = Visit(i, f"1{u}1{1-d}0", f"0{1-u}{d}", str(low), OUTPUTS[u][low])
        if v != expected:
            raise AssertionError(("unexpected visit", expected, v))
        if diagnostic and i < n:
            _, (alt,) = sample(x, [(t+15, -6, 9)], backend, flip=(t+2, -13))
            if alt != OUTPUTS[u][1-low]:
                raise AssertionError(("unexpected diagnostic", i, alt))
        if i < n:
            records.append(v)
        if v.fires:
            break
    target = next((WIDTH*i+15 for i, (d, u) in enumerate(zip(program, word, strict=True))
                   if d == u == "1"), None)
    if first != target:
        raise AssertionError(("wrong first report", target, first))
    return name, records, first


def check_return(program: str, word: str, rounds: int, backend: str = "auto") -> str:
    """Check all higher rays and the first activated register every 15 ticks."""
    if rounds < 1:
        raise ValueError("positive round count required")
    x = install(program, word)
    i = next((k for k, (d, u) in enumerate(zip(program, word, strict=True))
              if d == u == "1"), None)
    start = x.start-WIDTH if i is None else -PERIOD-WIDTH*i
    windows = [(PERIOD*k, start+PERIOD*k, 17+WIDTH-start) for k in range(rounds+1)]
    name, data = sample(x, windows, backend)
    for k, s in enumerate(data):
        expected = data[0] if i is None or k % 2 == 0 else "0"+data[0][1:]
        if s != expected:
            raise AssertionError(("return mismatch", k))
    return name


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", default="0101")
    parser.add_argument("--word", default="1011")
    parser.add_argument("--rounds", type=int, default=32)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    engine, visits, report = replay(args.program, args.word, args.backend, args.diagnostic)
    check_return(args.program, args.word, args.rounds, args.backend)
    print(f"{engine}, {args.rounds} returns checked")
    for v in visits:
        print(f"{v.tick:5d}  {v.initial}  {v.generated}  {v.written}  {v.output}")
    if report is None:
        print("No fixed-site hit during replay")
    else:
        print(f"First fixed-site hit at tick {report}")
