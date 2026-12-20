"""Repeated signed writes controlled by the actual next-letter signal."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_turn as turn
from research.track.spool import spindle_axle_dial_meter_turn_stock as stock

SENSE = ((12, 0, 1), (0, 0, 0))


class Visit(NamedTuple):
    tick: int
    enable: int
    direction: int
    value: int
    written: int


def patch(row, p):
    if p not in (0, 1):
        raise ValueError("initial enable must be a bit")
    j = 9-row.start
    return Row(row.data[:j]+"0"+str(int(p))+row.data[j+2:], row.start, row.left, row.right)


def train(x, y, count, *, p=1, tail=False, script="R"):
    return patch(turn.layout(x, y, count, script, tail=tail), p)


def source(x, y, word, payload="1", *, p=1, script="R"):
    raw = stock.layout(x, y, word, payload, SENSE, script)
    return raw._replace(row=patch(raw.row, p))


def address(k):
    if k < 0:
        raise ValueError("negative visit")
    return turn.FIRST+turn.STRIDE*k, 163+turn.STRIDE*k


def edit(k, kind):
    """The runner samples a row just before applying its diagnostic flip."""
    t, i = address(k)
    return {"enable": (t, i+4), "low": (t+1, i+3), "high": (t+2, i+2)}[kind]


def observe(row, count, *, mark=None, flip=None, backend="auto"):
    """One raw five-site input, two write sites and a stationary NOR."""
    windows = [(1, 7, 1)]
    if mark is not None:
        windows.append((*mark, 1))
    for k in range(count+1):
        t, i = address(k)
        windows.extend(((t, i, 5), (t+1, i+3, 1), (t+2, i+2, 1)))
    engine, data = sample(row, windows, backend=backend, flip=flip)
    nor = int(data.pop(0))
    generated = int(data.pop(0)) if mark is not None else None
    visits = []
    for k, (bits, lo, hi) in enumerate(zip(data[::3], data[1::3], data[2::3], strict=True)):
        visits.append(Visit(address(k)[0], int(bits[4]), int(bits[1]),
                            int(bits[0]+bits[2], 2), int(hi+lo, 2)))
    return engine, nor, generated, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, choices=(0, 1))
    parser.add_argument("y", type=int, choices=(0, 1))
    parser.add_argument("--enable", type=int, default=1, choices=(0, 1))
    parser.add_argument("--source", help="use this eight-phase data word instead of the compact train")
    parser.add_argument("--payload", default="1")
    parser.add_argument("--count", type=int, default=4, help="compact train charge")
    parser.add_argument("--tail", action="store_true", help="one extra padding pulse in compact mode")
    parser.add_argument("--flip", choices=("source", "enable", "low", "high"))
    parser.add_argument("--at", type=int, default=0, help="visit index for a diagnostic flip")
    parser.add_argument("--all", action="store_true", help="show all preliminary source visits")
    args = parser.parse_args()
    if args.source:
        b = source(args.x, args.y, args.source, args.payload, p=args.enable)
        row, mark, count = b.row, b.mark, b.lead
    else:
        row = train(args.x, args.y, args.count, p=args.enable, tail=args.tail)
        mark, count = None, args.count
    if args.flip == "source":
        if mark is None:
            parser.error("flipping the generated mark requires --source")
        flip = mark
    elif args.flip:
        if not 0 <= args.at <= count:
            parser.error("visit outside the guaranteed interval")
        flip = edit(args.at, args.flip)
    else:
        flip = None
    engine, nor, generated, visits = observe(row, count, mark=mark, flip=flip)
    print(engine, "NOR", nor)
    if mark is not None:
        print("source", mark, generated, "poll", count)
    print("tick enable direction value written")
    for visit in visits if args.all or mark is None else visits[-3:]:
        print(*visit)
