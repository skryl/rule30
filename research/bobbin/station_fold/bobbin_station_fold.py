"""Check the raw Rule 30 inputs, every NAND and fixed detector of a five-rule fold.

One moving block recurs after a dyadic delay. Use its finite inverse
for exact, inexpensive checks across the gap, including in a separate
diagnostic copy. The ordinary crossing runs unmodified Rule 30.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.bobbin.station.bobbin_station import BASE, PREFIX, block, inverse, west
from research.bobbin.station_array.bobbin_station_array import (
    FIRST, MASK, STEP, Crossing, bits, gates, move, read, slot,
)

WATCH = (block("invert") << 1) | (1 << 278)


def cell(d: int) -> tuple[str, ...]:
    return ("invert", "keep" if d else "invert", "clear" if d else "invert", "invert", "keep")


def program(data: tuple[int, ...]) -> tuple[str, ...]:
    startup = ("invert", "keep", "keep", "invert", "invert")
    return PREFIX[:23] + startup + tuple(op for d in data for op in cell(d)) + ("erase",)


@dataclass(frozen=True)
class Trace(Crossing):
    samples: tuple[int, ...]


@dataclass(frozen=True)
class Delayed:
    edge: tuple[int, ...]
    data: tuple[int, ...]
    reports: tuple[int, ...]


def crossing(pair: str, word: str) -> Trace:
    """Measure all signals on a single period representative."""
    if len(pair) != 2:
        raise ValueError("the leading operand pair must contain two bits")
    p, q = bits(pair)
    data = bits(word)
    n = len(data)
    field, width = west(program(data))
    assert width == read(n) + 272
    initial = x = field | ((BASE+p+2*q) << (width+6))
    hits, inputs, outputs = [], [], []
    for t in range(read(n)):
        j = width-t  # index of local site 1
        if x >> (j-273) & MASK == WATCH:
            hits.append(t)
        if t in (8, 552):
            inputs.append(x >> j & 1)
        elif t in (5992, read(n)-264):
            outputs.append(x >> j & 1)
        if t >= FIRST:
            off = (t-FIRST) % STEP
            if off == 0:
                outputs.append(x >> (j-273) & 1)
            elif off == 272:
                inputs.append(x >> (j-1) & 1)
            elif off == 824:
                outputs.append(x >> j & 1)
            elif off == 1088:
                outputs.append(x >> (j+5) & 1)
        x = move(x)
    expected = [p, q, *data]
    for a, b in gates(n):
        expected.append(1-expected[a]*expected[b])
    assert inputs + outputs == expected
    flag = p*q
    reports = [6256] if flag else []
    for i, d in enumerate(data):
        if d and not flag:
            reports.append(read(i))
        flag |= d
        if flag:
            reports.append(read(i)+816)
    assert reports == hits
    positions = [slot(n, i) for i in range(n)]
    assert all(j > 62 for j in positions)
    cells = tuple(x >> (width-read(n)+j-1) & 1 for j in positions)
    return Trace(pair, word, initial, width, x, cells, tuple(hits), tuple(inputs+outputs))


def delayed(c: Trace, changes: str) -> Delayed:
    """Evaluate a later copy after flipping one simultaneous subset at storage.

    A period dividing 2**(width+62) on this observed prefix also divides
    the proof's 2**(width+63). The final step before storage uses index
    zero at the detector's west edge, so no discarded bits are needed.
    """
    n = len(c.word)
    if len(changes) != n:
        raise ValueError("the mask and data word must have equal lengths")
    edits = bits(changes)
    x = c.stored
    for i, b in enumerate(edits):
        x ^= b << (c.width-read(n)+slot(n, i)-1)
    edge, data, hits = [], [], []
    for t in reversed(range(read(n))):
        y = inverse(x, c.width+62, 0, 0)
        assert move(y) == x
        x = y
        j = c.width-t
        window = x >> (j-273) & MASK
        if window == WATCH:
            hits.append(t)
        if t >= FIRST:
            off = (t-FIRST) % STEP
            if off == 0:
                edge.append(window & 1)
            elif off == 272:
                data.append(x >> (j-1) & 1)
    edge.reverse()
    data.reverse()
    hits.reverse()
    if 1 in edits:
        i = edits.index(1)
        t = read(i)
        assert [u for u in hits if u < t] == [u for u in c.reports if u < t]
        assert edge[i] == int(c.word[i])
        assert data[i] == 1-int(c.word[i])
        clear = c.pair != "11" and "1" not in c.word[:i]
        assert (t in hits) == (clear and c.word[i] == "0")
    else:
        assert x == c.initial and tuple(hits) == c.reports
        assert tuple(data) == bits(c.word)
        assert tuple(edge) == tuple(1-d for d in data)
    return Delayed(tuple(edge), tuple(data), tuple(hits))


def source(c: Trace) -> int | None:
    """Independent compressed five-rule execution. Use short words."""
    from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

    data = bits(c.pair + c.word)
    circuit = gates(len(c.word))
    pool = Pool()
    result = pool.execute(pool.compile(data, circuit), len(data)+len(circuit))
    assert tuple(r.phase for r in result.reports) == tuple(1+2*b for b in c.samples)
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
    print("Selected inputs", *c.samples[:n+2])
    print("Selected NANDs", *c.samples[n+2:])
    print(f"Add the chosen crossing index times 2^{c.width+63} to local ticks")
    print("Ordinary alarms", c.reports)
    result = delayed(c, args.mask if args.mask is not None else "0"*n)
    print("Later western bits", result.edge)
    print("Later data bits", result.data)
    print("Later alarms before storage", result.reports)
    if args.source:
        print("First empty FIFO command", source(c))


if __name__ == "__main__":
    main()
