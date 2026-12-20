"""A padding train provides the real q2 timing input to the five release rays."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_axle_dial_meter_guard import (
    MASK, SEAM, SEED, _pairs, _rewind, bits,
)

PAD = 0xFC710
Q2 = 0x9D36


class Release(NamedTuple):
    tick: int
    pin: int
    mode: int
    value: int


def lower(west, invert):
    """Prepare the 49-ray interface with either polarity on x0."""
    lo = 0x354AB28B4CD ^ (((1 << 42)-1)*int(invert))
    z = _rewind(west, 42, _pairs(lo, 0xD4AAB4CCAA, 42))
    z = _rewind(z+bits(SEED ^ int(invert), 49), 102,
                _pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    return z+bits(MASK, 120)+bits(SEAM, 24)


def source(count, *, stride=128):
    if count < 0 or stride < 1:
        raise ValueError("use a nonnegative count and a positive stride")
    return bits(PAD, 20)*(8*stride*count)+bits(Q2, 16)


def layout(count, register, *, invert=True, mode=1, stride=128):
    """x0 is site 7 at tick 144. For i from 1 to 4, xi is site 7-i."""
    if register not in range(8) or mode not in (0, 1):
        raise ValueError("expected a three-bit register and a mode bit")
    digits = f"{register:03b}"
    west = digits[0]+digits[1]+str(mode)+digits[2]
    left = lower(west, invert)
    return Row(left+source(count, stride=stride), 56-len(left), "10")


def observe(row, count, *, stride=128, flip=None, backend="auto"):
    ticks = [144+96*stride*k for k in range(count+1)]
    engine, data = sample(row, [(t, t-141, 5) for t in ticks], backend, flip=flip)
    visits = [Release(t, int(x[4]), int(x[2]), int(x[:2]+x[3], 2))
              for t, x in zip(ticks, data, strict=True)]
    return engine, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("register", type=int)
    parser.add_argument("--normal", action="store_true", help="x0 low while waiting")
    parser.add_argument("--mode", type=int, default=1)
    parser.add_argument("--stride", type=int, default=128)
    args = parser.parse_args()
    x = layout(args.count, args.register, invert=not args.normal,
               mode=args.mode, stride=args.stride)
    engine, visits = observe(x, args.count, stride=args.stride)
    print(engine)
    for v in visits:
        print(*v)
