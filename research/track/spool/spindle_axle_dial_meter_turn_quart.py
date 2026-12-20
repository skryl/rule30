"""Run an arbitrary four-slot cyclic script on a moving signed counter."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_axle_dial_meter_guard import bits
from research.track.spool.spindle_axle_dial_meter_pads import PAD
from research.track.spool.spindle_axle_dial_meter_turn import STRIDE
from research.track.spool.spindle_axle_dial_meter_turn_tempo import header

# Each pair is the program field on rays 6..56 and the clock phase
# to its east. The low three cells are filled with the input register.
PANELS = (
    (0x2D999BBB8A920, 6),
    (0x4F267851E7C48, 90),
    (0x4F267851E6B80, 90),
    (0x121F9EEC60878, 6),
    (0x4F267851E7C60, 90),
    (0x283FC7D23C588, 54),
    (0x121F9EEC4DC20, 6),
    (0x2D9829F7FA938, 6),
    (0x4F267851E6BA0, 90),
    (0x121F9EEC4CD48, 6),
    (0x283FC7D23C5E0, 54),
    (0x2D9829F7FA218, 6),
    (0x121F9EEC61540, 6),
    (0x2D9829F7FA908, 6),
    (0x2D9829F7FA220, 6),
    (0x2D999BBB8A930, 6),
)


class Visit(NamedTuple):
    tick: int
    command: int
    direction: int
    value: int
    written: int


def mask(x, low):
    return (((x >> 5 ^ x >> 7) & (x >> 9)) ^
            ((1 ^ (x >> 3)) & (x >> 6) & low)) & 1


def seed(field, value, direction):
    return field + 4*(value % 2) + 2*(direction ^ mask(field, value % 2)) + value//2


@lru_cache(maxsize=3)
def bank(phase):
    """Fixed eastern clock. Return sites 57..200 and the common 20-site tail."""
    u = int((header(1, 0, 0, 0) + bits(PAD, 20)*12)[::-1], 2)
    for _ in range(12+phase):
        u ^= (u >> 1) | (u >> 2)
    return bits((u >> 51) % (1 << 144), 144), bits((u >> 195) % (1 << 20), 20)


def board(script, value, direction):
    """Script in execution order. 0 holds, 1 updates. 1 as sign means add."""
    if len(script) != 4 or set(script) - {"0", "1"}:
        raise ValueError("expected four instruction bits in execution order")
    if value not in range(4) or direction not in (0, 1):
        raise ValueError("expected a two-bit value and a direction bit")
    field, phase = PANELS[int(script[::-1], 2)]
    suffix, tail = bank(phase)
    data = bits(seed(field, value, direction), 51) + suffix
    return Row(data, 6, "0", tail)


def address(k):
    if k < 0:
        raise ValueError("negative visit")
    return STRIDE*k, 6+STRIDE*k


def edit(k, offset):
    """The flip follows sampling the indicated poll."""
    t, j = address(k)
    return t, j+offset


def observe(row, last, *, flip=None, backend="auto"):
    if last < 0:
        raise ValueError("negative visit")
    windows = []
    for k in range(last+1):
        t, j = address(k)
        windows.extend(((t, j, 10), (t+1, j+3, 1), (t+2, j+2, 1)))
    engine, data = sample(row, windows, backend=backend, flip=flip)
    visits = []
    for k, (raw, low, high) in enumerate(zip(data[::3], data[1::3], data[2::3], strict=True)):
        x = int(raw[::-1], 2)
        direction = int(raw[1]) ^ mask(x, int(raw[2]))
        visits.append(Visit(address(k)[0], int(bool(x & 24)), direction,
                            int(raw[0]+raw[2], 2), int(high+low, 2)))
    return engine, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("script", help="four bits in execution order")
    parser.add_argument("value", type=int, choices=range(4))
    parser.add_argument("direction", type=int, choices=(0, 1))
    parser.add_argument("--last", type=int, default=8)
    parser.add_argument("--flip", choices=("sign", "command", "delay"))
    parser.add_argument("--at", type=int, default=0, help="poll at which to apply the diagnostic")
    args = parser.parse_args()
    start = board(args.script, args.value, args.direction)
    if args.flip:
        if not 0 <= args.at <= args.last:
            parser.error("edit outside observation interval")
        offset = {"sign": 1, "command": 4, "delay": 5}[args.flip]
        if offset == 4 and args.script not in ("0000", "1111"):
            parser.error("the command intervention needs a constant script")
        if offset == 5 and (args.script*2)[args.at % 4:args.at % 4+4] != "0100":
            parser.error("the delay intervention needs a poll whose next four commands are 0100")
        flip = edit(args.at, offset)
    else:
        flip = None
    engine, visits = observe(start, args.last, flip=flip)
    print(engine)
    print("tick command direction value written")
    for record in visits:
        print(*record)
