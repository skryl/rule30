"""Replay a signed counter that reverses direction on an odd hold."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial
from research.track.spool.spindle_axle_dial_meter_guard import bits, record
from research.track.spool.spindle_axle_dial_meter_pads import PAD, Q2
from research.track.spool.spindle_axle_dial_meter_turn import STRIDE
from research.track.spool.spindle_axle_dial_meter_turn_pulse import SENSE

HEADER = 0xE203887E21F8E21F887E21B1A3245C62D16893714680C000
FIRST = 156


class Board(NamedTuple):
    row: Row
    mark: tuple[int, int] | None
    lead: int


class Visit(NamedTuple):
    tick: int
    enable: int
    gap: int
    direction: int
    value: int
    direction_cell: int
    written: int


def header(x, y, a, p):
    """Only sites 6–8 depend on the three literal inputs."""
    if any(b not in (0, 1) for b in (x, y, a, p)):
        raise ValueError("expected three literal bits and a phase bit")
    return bits(HEADER + (0xB0 if p else 0x3F0) + 4*x + 2*y + a, 195)


def endless(x, y, a, *, p=0):
    return Row(header(x, y, a, p), 6, "0", bits(PAD, 20))


def train(x, y, a, count, *, p=0, tail=False):
    if count < 0:
        raise ValueError("negative count")
    cells = header(x, y, a, p) + bits(PAD, 20)*(1024*count + int(bool(tail)) + 1)
    return Row(cells + bits(Q2, 16), 6)


def source(x, y, a, word, payload="1", *, ordinal=0, pos=0):
    """Number of setup polls depends on dimensions, independent of mark."""
    src = dial.layout(word, payload, [], ordinal, pos)
    nominal = src.begin + (1752 + 3456*128)*len(SENSE) + 1080
    assert nominal % 12 == 0
    lead = (nominal//12 + 17 + 1023)//1024
    align = 1024*lead - (nominal//12 + 17)
    p = int(lead % 2 == 0)
    bank = "".join(record(*e, 128) for e in reversed(SENSE))
    data = (header(x, y, a, p) + bits(PAD, 20)*align + dial.commands("A") +
            dial.commands("BPBMB") + bank + src.row.data[346:])
    time, site = src.mark
    mark = time, site-src.row.start+6+len(data)-len(src.row.data)
    return Board(Row(data, 6), mark, lead)


def address(k):
    if k < 0:
        raise ValueError("negative visit")
    t = FIRST + STRIDE*k
    return t, t+6


def edit(k, kind):
    """Diagnostic flips happen immediately after sampling the designated row."""
    t, j = address(k)
    return {"low": (t, j+2), "direction": (t+1, j+2)}[kind]


def observe(row, count, *, mark=None, flip=None, backend="auto"):
    if count < 0:
        raise ValueError("negative count")
    windows = []
    for k in range(count+1):
        t, j = address(k)
        windows.extend(((t, j, 5), (t+1, j+2, 2), (t+2, j+2, 1)))
    if mark is not None:
        windows.append((*mark, 1))
    order = sorted(range(len(windows)), key=windows.__getitem__)
    engine, samples = sample(row, [windows[i] for i in order], backend=backend, flip=flip)
    data = [""]*len(order)
    for i, cells in zip(order, samples, strict=True):
        data[i] = cells
    generated = int(data.pop()) if mark is not None else None
    visits = []
    for k, (raw, first, high) in enumerate(zip(data[::3], data[1::3], data[2::3], strict=True)):
        visits.append(Visit(address(k)[0], int(raw[4]), int(raw[3]), int(raw[1]),
                            int(raw[0]+raw[2], 2), int(first[0]), int(high+first[1], 2)))
    return engine, generated, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("x", "y", "a"):
        parser.add_argument(name, type=int, choices=(0, 1))
    parser.add_argument("--start", type=int, default=0, choices=(0, 1))
    parser.add_argument("--count", type=int, default=8, help="last poll")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--finite", action="store_true", help="end the train with q2")
    mode.add_argument("--source", help="use a real eight-phase data word and the sense program")
    parser.add_argument("--payload", default="1")
    parser.add_argument("--tail", action="store_true", help="one extra pad in finite mode")
    parser.add_argument("--flip", choices=("source", "low", "direction"))
    parser.add_argument("--at", type=int, default=0, help="poll index of the diagnostic flip")
    parser.add_argument("--all", action="store_true", help="show all preliminary source polls")
    args = parser.parse_args()
    inputs = args.x, args.y, args.a
    if args.source is not None:
        b = source(*inputs, args.source, args.payload)
    elif args.finite:
        b = Board(train(*inputs, args.count, p=args.start, tail=args.tail), None, args.count)
    else:
        b = Board(endless(*inputs, p=args.start), None, args.count)
    if args.flip == "source":
        if not b.mark:
            parser.error("the generated mark requires --source")
        flip = b.mark
    elif args.flip:
        if not 0 <= args.at <= b.lead:
            parser.error("flip outside observation interval")
        flip = edit(args.at, args.flip)
    else:
        flip = None
    engine, mark, visits = observe(b.row, b.lead, mark=b.mark, flip=flip)
    print(engine)
    if b.mark:
        print("source", b.mark, mark, "visit", b.lead)
    print("tick enable gap direction value direction_cell written")
    for visit in visits if args.all or not b.mark else visits[-4:]:
        print(*visit)
