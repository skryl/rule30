"""Reuse a count as an index into successive stationary two-site displays."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop.carrier29 import plates
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


FIELDS = ("011011011111011110001111", "000110110111101111101111")
WIDTH = 1008
TICKS = 718


@cache
def field(bit, phase):
    """One balanced payload bit. Input and output phases differ by seven."""
    chunks = []
    for c in FIELDS[bit]:
        chunks.append(plates(int(c))[(1+phase) % 29])
        phase += c == "0"
    return "".join(reversed(chunks))


def board(bits, data):
    bits, data = binary(bits), binary(data)
    src = counter.board("".join(c*10 for c in bits))
    phase = 23+50*len(bits)
    slots = [field(int(c), (phase+7*i) % 29) for i, c in enumerate(data)]
    return Row("".join(reversed(slots))+src.data, src.start-WIDTH*len(data),
               src.left, src.right)


class Panel(NamedTuple):
    first: int
    left: int
    samples: tuple[str, ...]


def ports(size, widths):
    """Only geometry is used to choose the sampling schedule."""
    t = 6+4880*size
    n = 2+7150*size
    for width in widths:
        yield [(t+WIDTH*j+43, t-n-19, 2) for j in range(width)]
        t += TICKS*width
        n += WIDTH*width


def observe(bits, *tables, backend="auto"):
    """Order each raw pair high-site first, as (match & b, match & !b)."""
    if not tables or any(not table for table in tables):
        raise ValueError("a display requires at least one field")
    row = board(bits, "".join(tables))
    probes = list(ports(len(bits), map(len, tables)))
    windows = sorted({w for group in probes for w in group})
    engine, samples = sample(row, windows, backend)
    raw = dict(zip(windows, samples))
    return engine, tuple(Panel(p[0][0], p[0][1], tuple(raw[w][::-1] for w in p))
                         for p in probes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("tables", nargs="+")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, panels = observe(args.bits, *args.tables, backend=args.backend)
    print("Engine", engine)
    for panel in panels:
        print(panel)


if __name__ == "__main__":
    main()
