"""A late signed marker chooses direction of a physically initialized counter."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.track.spool import spindle_axle_dial_meter_west as west
from research.track.spool import spindle_axle_dial_meter_west_rom as rom

PRESET = (
    ((0, 4), (0, 14), (1, 9), (0, 12), (0, 6), (0, 4)),
    ((1, 7), (0, 6), (0, 9), (0, 6), (0, 12), (1, 8)),
    ((0, 12), (0, 4), (1, 8), (1, 8), (0, 9), (0, 3)),
    ((1, 7), (0, 12), (0, 6), (0, 6), (1, 7), (0, 6)),
)


class Report(NamedTuple):
    engine: str
    source: int
    sign: int
    counts: tuple[int, ...]
    panels: tuple[str, ...]


def layout(word, payload, count, *, ordinal=0, pos=0, scale=1, crop=None):
    if count not in range(4):
        raise ValueError("expected a two-bit starting count")
    return west.layout(word, payload, gates=west.INVERT+PRESET[count], armed=None,
                       ordinal=ordinal, pos=pos, scale=scale, crop=crop)


def observe(board, *, last=8, flip=False, backend="auto"):
    """Read all 256 physical table sites as well as both raw digits.

    A diagnostic change applies to the generated mark alone, immediately
    after reading it. Both operands retain their requested initial values.
    """
    if board.armed is not None:
        raise ValueError("expected the standard seven-pulse exit")
    if last < 0 or (board.through is not None and last > board.through):
        raise ValueError("requested visit outside retained cone")
    end = board.time+16*len(board.gates)+7
    visits = range(end+364, end+365+4*last, 4)
    queries = [(*board.source, 1), (end, 15-end, 1)]
    queries.extend((t, i-t, 1) for t in visits for i in (51, 178))
    queries.extend((t+4000, 15-(t+4000), 2141) for t in visits)
    if board.through is not None:
        assert min(j-t for t, j, _ in queries) >= board.row.start
    # For long captures a later counter visit can follow the first panel.
    order = sorted(range(len(queries)), key=lambda i: queries[i][0])
    engine, raws = sample(board.row, [queries[i] for i in order], backend=backend,
                          flip=board.source if flip else None)
    data = [""] * len(raws)
    for i, z in zip(order, raws, strict=True):
        data[i] = z
    digits = data[2:2+2*len(visits)]
    counts = tuple(int(q)+2*int(d) for q, d in zip(digits[::2], digits[1::2], strict=True))
    positions = rom.certificate()[1]
    panels = tuple("".join(line[j] for j in positions) for line in data[-len(visits):])
    return Report(engine, int(data[0]), int(data[1]), counts, panels)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("count", type=int, choices=range(4))
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--last", type=int, default=8)
    parser.add_argument("--crop", action="store_true")
    parser.add_argument("--flip", action="store_true", help="diagnostic one-cell source edit")
    parser.add_argument("--table", type=lambda t: int(t, 0), default=0x96,
                        help="truth table, e.g. 0x96 for odd parity")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.count, ordinal=args.ordinal,
               pos=args.pos, scale=args.scale, crop=args.last if args.crop else None)
    result = observe(x, last=args.last, flip=args.flip)
    print(result.engine, "mark", x.source, result.source, "sign", result.sign)
    print("first count at", x.time+483, "values", *result.counts)
    print("ray", rom.address(args.table), "4000 ticks later", *(p[args.table] for p in result.panels))
