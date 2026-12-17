"""Follow an initialized wave tape into a stream of repeated NAND writes."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import pair
from research.general.rule30.rule30 import Row
from research.general.target_switch.target_switch import packet
from research.general.wave_archive.wave_archive import DOCK, PERIOD, background, padded
from research.general.wave_tape.wave_tape import COMMANDS, WIDTH, TICKS, _read, _round, _show, records

ENTER = (0x69785B, 0x281147)


@lru_cache(maxsize=64)
def prefix(mode, commands, size):
    """Load the entry word, then invert each earlier instruction."""
    count = size-WIDTH*len(commands)-24
    if count < 0:
        raise ValueError("too few cells for this program")
    head, ring = background()
    word = int((head+ring*(1+count//PERIOD))[:count] or "0", 2)
    steps = [(ENTER[mode], 24, 15)]
    steps.extend((COMMANDS[p], WIDTH, TICKS) for p in reversed(commands))
    for code, width, time in steps:
        mask = (1 << (2*time))-1
        target, word = word, code
        for j in reversed(range(count)):
            cell = (evolve((word & mask) << 1, time) ^ (target >> j)) & 1
            word = (word << 1) | cell
        count += width
    return format(word, f"0{size}b")[::-1]


def seed(mode, v, items):
    """Full finite patch on the fixed periodic left and blank right tails."""
    commands = padded(records(items))
    size = DOCK+64+PERIOD*(1+len(commands)//3)
    _, ring = background()
    return Row(prefix(mode, commands, size)+packet(1, v), -size, ring[64:]+ring[:64], "0")


def window(mode, v, items, count):
    commands = padded(records(items))
    size = WIDTH*len(commands)+24*(count+3)
    return Row(prefix(mode, commands, size)+packet(1, v), -size)


@dataclass(frozen=True)
class Reading:
    tick: int
    site: int
    preload: tuple
    first: tuple
    late: tuple


def replay(mode, v, items, count, flip=False, at=None, mask=(1, 0)):
    """One evolving packed row. The optional edit numbers start at 1."""
    if count <= 0:
        raise ValueError("supply a positive number of addresses")
    if at is not None and not 1 <= at <= count:
        raise ValueError("edit outside the displayed addresses")
    items = tuple(items)
    if flip and not items:
        raise ValueError("the initial diagnostic needs at least one record")
    row = window(mode, v, items, count)
    state, offset = packed(row.data), -row.start
    n = len(padded(records(items)))
    for k in range(n):
        state, _ = _round(state, k, offset, "00001" if flip and not k else "00000")
        offset -= WIDTH
    state = evolve(state, 45)
    offset -= 72
    # At each early write, the next preload precedes this address's late write.
    state = evolve(state, 2)
    loaded = _read(state, offset-24)
    state = evolve(state, 13)
    for j in range(1, count+1):
        offset -= 24
        first = _read(state, offset)
        state = evolve(state, 2)
        future = _read(state, offset-24) if j < count else None
        state = evolve(state, 3)
        if at == j:
            state ^= (mask[0] << offset) | (mask[1] << (offset+4))
        late = (state >> offset) & 1, (state >> (offset+4)) & 1
        yield Reading(50*n+45+15*j, -30*n-27-9*j, loaded, first, late)
        state = evolve(state, 10)
        loaded = future


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cv", type=pair, help="control mode followed by the input bit")
    parser.add_argument("records", nargs="*", type=pair, help="selector and bit update")
    parser.add_argument("--count", default=8, type=int)
    parser.add_argument("--flip", action="store_true", help="flip tick 23, site -7")
    parser.add_argument("--at", type=int, help="change the late reading at this address")
    parser.add_argument("--mask", type=pair, default=(1, 0), help="late-cell flips, default 10")
    args = parser.parse_args()
    try:
        print(" tick  site  load  first  late")
        for e in replay(*args.cv, args.records, args.count, args.flip, args.at, args.mask):
            print(f"{e.tick:5} {e.site:5}    {_show(e.preload)}     {_show(e.first)}    {_show(e.late)}")
    except ValueError as exc:
        parser.error(str(exc))
