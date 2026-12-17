"""One generated Queue write can break a row of 13-tick oscillators."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.watch_head_canal.overview.watch_head_canal import COLUMNS, HEAD, SPACER, evolve, launch

SLAB = sum((COLUMNS[-i] & 1) << (i-1) for i in range(1, 534))
NORMAL = tuple(sum(((COLUMNS[3-i] >> t) & 1) << i for i in range(4)) for t in range(13))
PULSE = 7  # 1110 in increasing order of sites
BREAK = 4  # 0010


def fuel(b):
    if b not in (0, 1):
        raise ValueError("one binary symbol required")
    return SPACER | (evolve(HEAD << 10, 1+4*launch(0, str(int(b)))) << 51)


def install(m, b, guard, periods):
    """Full cells starting at -533*periods+1, with a blank eastern tail."""
    if min(m, guard, periods) < 0:
        raise ValueError("negative station")
    w = 533*(m+periods)
    row = SLAB * (((1 << w)-1)//((1 << 533)-1)) | (fuel(b) << w)
    pos = 533*(periods+guard)+252
    return row & ~(1 << pos) if pos < row.bit_length() else row


def contact(m):
    return 1131+1677*m


class Record(NamedTuple):
    station: int
    pulses: int
    low_pin: int | None
    alarm: int | None
    period_loss: int | None


def replay(m, b, stations=2, guard=None, edit_write=False, edit_pin=None):
    """Read four fixed cells at every tick, independently at each station."""
    if m < 0 or stations < 1 or (guard is not None and guard < 0):
        raise ValueError("invalid layout")
    if edit_pin is not None and not 0 <= edit_pin < stations:
        raise ValueError("pin outside observed stations")
    if edit_write and edit_pin is not None:
        raise ValueError("select only one diagnostic")
    guard = m if guard is None else guard
    active = bool(b) and m <= guard
    if (edit_write or edit_pin is not None) and not active:
        raise ValueError("diagnostics require an open positive run")
    if edit_pin is not None and m+edit_pin == 0:
        raise ValueError("pin theorem requires a preceding station")
    ticks = contact(m+stations-1)+80
    periods = ticks//533+stations+2
    row = install(m, b, guard, periods)
    origin = 533*periods-1
    reads = [[0, None, None, None] for _ in range(stations)]
    history = [[None]*13 for _ in range(stations)]
    for t in range(ticks):
        if t == 196 and b:
            writer = origin+533*m+248
            if (row >> writer) & 1:
                raise AssertionError("generated cell should be low")
            if edit_write:
                row |= 1 << writer
        if edit_pin is not None and t == contact(m+edit_pin):
            pin = origin-533*edit_pin+4
            if (row >> pin) & 1:
                raise AssertionError("incoming cell should be low")
            row |= 1 << pin
        for j, data in enumerate(reads):
            if data[2] is not None:
                continue
            d = origin-533*j
            face = (row >> (d-3)) & 15
            previous = history[j][t % 13]
            history[j][t % 13] = face >> 3
            if previous is not None and previous != face >> 3:
                data[3] = t
            if face == BREAK:
                data[2] = t
            elif face != NORMAL[t % 13]:
                raise AssertionError(("unexpected phase", j, t, face))
            if face == PULSE:
                data[0] += 1
                if not ((row >> (d+4)) & 1) and data[1] is None:
                    data[1] = t
        row = (row << 1) ^ (row | (row >> 1))
    for j, data in enumerate(reads):
        hit = active and not edit_write and (edit_pin is None or j < edit_pin)
        alarm = contact(m+j)+12 if hit else None
        if data[2:] != [alarm, alarm]:
            raise AssertionError((j, data, alarm))
        if m+j > 0 and edit_pin is None and not edit_write:
            if data[1] != (contact(m+j) if hit else None):
                raise AssertionError(("pin", j, data))
    return tuple(Record(-533*j, *data) for j, data in enumerate(reads))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--bit", dest="b", type=int, default=1)
    parser.add_argument("--guard", type=int)
    parser.add_argument("--stations", type=int, default=3)
    parser.add_argument("--edit-write", action="store_true")
    parser.add_argument("--edit-pin", type=int)
    for item in replay(**vars(parser.parse_args())):
        print(item)
