"""A finite replay and exact long-delay checks for the five-rule storage family.

All ordinary updates start from one prepared Rule 30 row. Rewinding a
finite moving prefix evaluates its forward state across the dyadic gap.
The optional FIFO replay is an independent check of the source.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.bobbin.station.bobbin_station import BASE, PREFIX, block, inverse, west

FIRST = 7616
STEP = 1360
WATCH = (block("erase") << 1) | (1 << 278)
MASK = (1 << 279)-1


def bits(word: str) -> tuple[int, ...]:
    if set(word) - set("01"):
        raise ValueError("use binary words")
    return tuple(int(c) for c in word)


def cell(d: int) -> tuple[str, ...]:
    return ("erase", "keep" if d else "invert", "invert", "nand", "clear")


def program(data: tuple[int, ...]) -> tuple[str, ...]:
    body = tuple(op for d in data for op in cell(d))
    return PREFIX[:23] + cell(1) + body + ("set", "erase")


def read(i: int) -> int:
    return FIRST+STEP*i


def slot(n: int, i: int) -> int:
    return STEP*(n-i)-272


def move(x: int) -> int:
    return x ^ ((x >> 1) | (x >> 2))


@dataclass(frozen=True)
class Crossing:
    pair: str
    word: str
    initial: int
    width: int
    stored: int
    cells: tuple[int, ...]
    reports: tuple[int, ...]


@dataclass(frozen=True)
class Delayed:
    edge: tuple[int, ...]
    reports: tuple[int, ...]


def crossing(pair: str, word: str) -> Crossing:
    """Run from local tick zero through the common storage tick."""
    if len(pair) != 2:
        raise ValueError("the leading operand pair must contain two bits")
    p, q = bits(pair)
    data = bits(word)
    field, width = west(program(data))
    n = len(data)
    assert width == read(n)+544
    initial = x = field | ((BASE+p+2*q) << (width+6))
    hits = []
    for t in range(read(n)+1):
        k = width-t  # index of physical site 1
        if (x >> (k-273)) & MASK == WATCH:
            hits.append(t)
        if t in (8, 552, 5992):
            assert x >> k & 1 == {8: p, 552: q, 5992: 1-p*q}[t]
        if FIRST <= t < read(n):
            i, offset = divmod(t-FIRST, STEP)
            d = data[i]
            if offset == 0:
                assert x >> (k-273) & MASK == (WATCH | (1-d))
            elif offset == 280:
                assert x >> k & 1 == 1-d
            elif offset == 552:
                assert x >> k & 1 == d
            elif offset == 816:
                assert x >> (k+5) & 1 == 1-d
                operand = x >> (k+6) & 1
            elif offset == 824:
                assert x >> k & 1 == 1-d*operand
        if t != read(n):
            x = move(x)
    assert hits == ([6256] if p*q else []) + [read(i) for i, d in enumerate(data) if d]
    positions = [slot(n, i) for i in range(n)]
    assert all(j > 62 for j in positions)
    cells = tuple((x >> (width-read(n)+j-1)) & 1 for j in positions)
    return Crossing(pair, word, initial, width, x, cells, tuple(hits))


def delayed(c: Crossing, changes: str) -> Delayed:
    """Compute the following crossing, optionally after one simultaneous edit.

    The finite leading block has width m = width + 62 and period dividing
    P = 2**m. If S is the common storage tick, P-S+t forward steps have
    the same effect as S-t inverse steps. The inverse uses the two
    eastern zeros, including for diagnostic copies with changed records.
    """
    n = len(c.word)
    if len(changes) != n:
        raise ValueError("the mask and data word must have equal lengths")
    edits = bits(changes)
    x = c.stored
    for i, d in enumerate(edits):
        x ^= d << (c.width-read(n)+slot(n, i)-1)
    edge, hits = [], []
    for t in reversed(range(read(n))):
        y = inverse(x, c.width+62, 0, 0)
        assert move(y) == x
        x = y
        window = x >> (c.width-t-273) & MASK
        if window == WATCH:
            hits.append(t)
        if t >= FIRST and (t-FIRST) % STEP == 0:
            edge.append(window & 1)
    edge.reverse()
    hits.reverse()
    if 1 in edits:
        first = edits.index(1)
        t = read(first)
        assert [u for u in hits if u < t] == [u for u in c.reports if u < t]
        assert (t in hits) != (t in c.reports)
        assert edge[first] == int(c.word[first])
    else:
        assert x == c.initial and tuple(hits) == c.reports
        assert tuple(edge) == tuple(1-d for d in bits(c.word))
    return Delayed(tuple(edge), tuple(hits))


def gates(n: int) -> tuple[tuple[int, int], ...]:
    z = 2+n
    result = [(0, 1)]
    for i in range(2, n+2):
        result.extend(((i, i), (z, z+1), (z+2, z+2)))
        z += 3
    return tuple(result + [(z, z)])


def source(c: Crossing) -> int | None:
    """Compressed execution of the five-rule source. Cost grows quickly."""
    from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

    data = bits(c.pair + c.word)
    circuit = gates(len(c.word))
    pool = Pool()
    result = pool.execute(pool.compile(data, circuit), len(data)+len(circuit))
    samples = data + (1-data[0]*data[1],)
    assert tuple(r.phase for r in result.reports[:len(samples)]) == tuple(1+2*b for b in samples)
    assert bool(c.reports) == (result.empty is not None)
    return result.empty


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--pair", default="00")
    parser.add_argument("--mask", help="flip selected records in a separate run")
    parser.add_argument("--source", action="store_true", help="also run the independent FIFO")
    args = parser.parse_args()
    c = crossing(args.pair, args.word)
    n = len(c.word)
    print("Input", c.pair, c.word)
    print("Storage tick", read(n))
    print("Local sites", *(slot(n, i) for i in range(n)))
    print("Stored bits", *c.cells)
    print(f"For one crossing delay D = 2^{c.width+62}, add D to each alarm tick")
    print("Ordinary alarms", c.reports)
    result = delayed(c, args.mask if args.mask is not None else "0"*n)
    print("Later western bits", result.edge)
    print("Later alarms before storage", result.reports)
    if args.source:
        print("First empty FIFO command", source(c))


if __name__ == "__main__":
    main()
