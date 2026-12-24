"""Replay a delayed Rule 30 read and two restored literal programs.

All positions below are comoving. A window at j on tick t samples actual
cells starting at j+t. Neither the observations nor the clock modify a cell.
"""
from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

BASE = 0x146bf8295e1c4b914f1c2cf8abea5c6a58cffaff9ec41421ca99e457f55
CODES = ("0110011", "0011001", "1110011", "1011001")
MARKS = ("1001111", "11001001010")
STRIDES = (160, 2560)


@cache
def _shield(b):
    # Keep [−204,26] and obtain the second phase by direct scalar evolution.
    base = Row(f"{BASE:0233b}"[::-1][:231], -204, "01", "01110")
    if not b:
        return base.data
    *_, final = base.cone(-194, 36, 10)
    return "".join(map(str, final))


def board(k, b, go, target=0, *, shield=False):
    """Place a literal bit at 19, a target at 18 and an active low pin at 29+20k.

    With shield=True, use the whole 40-tick cycle on the west instead of a
    separate target. The eastern 01110 background always starts in phase at 27.
    """
    if (not isinstance(k, int) or k < 0
            or any(i not in (0, 1) for i in (b, go, target))):
        raise ValueError("expected a nonnegative distance index and three bits")
    if shield and target:
        raise ValueError("the shield supplies its own western payload")
    body = _shield(b) if shield else f"{int(target)}{1-b}0110001"
    data = body+"01110"*(4*k)+"01"+str(1-go)
    return Row(data, -204 if shield else 18, "01", "10011")


def counter(value, target=0, *, enabled=True, control=1):
    """Sites 16 to 19 hold the NAND target, high bit, low bit and control."""
    if value not in range(4) or target not in (0, 1) or control not in (0, 1):
        raise ValueError("expected a two-bit count and binary target and control")
    base = board(1, 1-control, enabled, value % 2)
    return Row(f"{int(target)}{value // 2}"+base.data, 16, "01", base.right)


# Preceding cells −119 through 16, least significant bit first.
# One constant for each high bit. Neither constant uses the low bit.
PREFIX = (0x65ed15869adf98cea77c710fc710fc710, 0x65ed5dbf022a29a30cb7910fc710fc710)
PAD = f"{0xfc710:020b}"[::-1]


def bank(value):
    """A live counter and the western input to the unbounded register."""
    x = counter(value)
    return Row(f"{PREFIX[value // 2]:0136b}"[::-1]+x.data[1:], -119, PAD[::-1], x.right)


def trip(value, tiles, backend="auto"):
    """Sample the full trit, then its physical write, on each tile of the first trip."""
    if tiles < 1:
        raise ValueError("need a positive number of tiles")
    windows = []
    for r in range(tiles):
        t = 24+12*r
        edge = t-19-20*r
        windows.extend(((t, edge, 16), (t+1, edge+11, 1)))
    engine, words = sample(bank(value), windows, backend)
    return engine, list(zip(words[::2], words[1::2], strict=True))


def reply(row, until, backend="auto"):
    """First of four replies in a bounded replay. The proof covers all ticks."""
    if until < 0:
        raise ValueError("negative stopping tick")
    engine, words = sample(row, ((t, t+19, 7) for t in range(until+1)), backend)
    return engine, next(((t, CODES.index(w)) for t, w in enumerate(words)
                         if w in CODES), None)


def visits(row, k, count, backend="auto"):
    """Return all marker times and complete patch snapshots at visit boundaries."""
    if k not in (0, 1) or count < 1:
        raise ValueError("use k=0 or k=1 and a positive number of visits")
    step, mark = STRIDES[k], MARKS[k]
    stop = step*count
    windows = ((t, t+18, 12+20*k if t % step == 0 else 3+len(mark))
               for t in range(stop+1))
    engine, words = sample(row, windows, backend)
    times = [i for i, w in enumerate(words[:-1]) if w.startswith(mark, 3)]
    return engine, times, words[::step]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--target", type=int, choices=(0, 1), default=0)
    parser.add_argument("--disabled", action="store_true")
    parser.add_argument("--visits", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--tiles", type=int, default=0,
                        help="replay a counter bank with initial value k from 0 to 3")
    args = parser.parse_args()
    if args.tiles:
        if args.disabled or args.bit or args.target or args.visits:
            parser.error("use only k, --tiles and --backend for the bank")
        engine, writes = trip(args.k, args.tiles, args.backend)
        print(engine, len(writes), "tiles, distinct pulse/write pairs", sorted(set(writes)))
        return
    x = board(args.k, args.bit, not args.disabled, args.target)
    ticks = 15*args.k+5
    engine, first = reply(x, ticks, args.backend)
    print(engine, "first reply through tick", ticks, first)
    if args.visits:
        _, times, snapshots = visits(x, args.k, args.visits, args.backend)
        print("markers", times)
        for n, data in enumerate(snapshots):
            print(n*STRIDES[args.k], data)


if __name__ == "__main__":
    main()
