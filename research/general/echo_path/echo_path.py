"""NAND selects one of two complete next pairs on a Rule 30 route."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import pair
from research.general.rule30.rule30 import Row
from research.general.wave_archive.wave_archive import DOCK, PERIOD, TERMINAL, background
from research.general.wave_tape.wave_tape import _read, _show

CODES = (0x086F, 0x386F, 0x1DBE, 0x32FE)
EXTRACT = 0x23050BB
ROUTES = (
    (0x82497A, 0x1A9), (0x829A51, 0x215), (0x8283D3, 0xF44B), (0x82C1EF, 0xF44B),
    (0x829AAC, 0x215), (0x8283FA, 0xD3), (0x82DF2A, 0x3E6364), (0x82DF2A, 0x249364),
    (0x8286C8, 0xF44B), (0x82C1EA, 0x3E6364), (0x2A27D7, 0x68), (0x828019, 0x78),
    (0x82DF2F, 0xF44B), (0x82C1EA, 0x249364), (0x828014, 0x78), (0x8283FA, 0x78),
)


def table(text):
    if len(text) != 4 or set(text)-{"0", "1"}:
        raise argparse.ArgumentTypeError("specify the 0 pair then the 1 pair, e.g. 0011")
    return pair(text[:2]), pair(text[2:])


UNIT = tuple(map(table, ("0011", "0111", "1011", "1100")))*2


def _index(p):
    return 2*p[0] + p[1]


def _instructions(tables):
    for a, b in tables:
        first, middle = ROUTES[4*_index(a)+_index(b)]
        yield EXTRACT, 26, 17
        yield first, 24, 15
        yield middle, 22, 13
        yield TERMINAL, 24, 15
        yield TERMINAL, 24, 15


@lru_cache(maxsize=64)
def prefix(tables, size):
    """Invert the indicated commands, leaving the input pair unspecified."""
    count = size - 120*len(tables)
    if count < 0:
        raise ValueError("too few cells for this program")
    word = 0
    if count:
        head, ring = background()
        word = int((head+ring*(1+count//PERIOD))[:count], 2)
    for code, width, time in reversed(list(_instructions(tables))):
        mask = (1 << (2*time))-1
        target, word = word, code
        for j in reversed(range(count)):
            cell = (evolve((word & mask) << 1, time) ^ (target >> j)) & 1
            word = (word << 1) | cell
        count += width
    return format(word, f"0{size}b")[::-1] if size else ""


def _bits(s):
    return format(CODES[_index(s)], "014b")[::-1]


def seed(s, tables):
    """Complete finite route with fixed period-2661 left and blank right tail."""
    tables = tuple(tables)
    size = DOCK+64+PERIOD*((len(tables)+1)//2)
    _, ring = background()
    return Row(prefix(tables, size)+_bits(s), -size, ring[64:]+ring[:64], "0")


def window(s, tables):
    """This window is independent of every later table or terminal field."""
    tables = tuple(tables)
    size = 120*len(tables)
    return Row(prefix(tables, size)+_bits(s), -size)


def _state(word, offset):
    return divmod(CODES.index((word >> offset) & 0x3FFF), 2)


@dataclass(frozen=True)
class Reading:
    tick: int
    site: int
    inputs: tuple
    first: tuple
    late: tuple
    sender: tuple
    preload: tuple
    destination: tuple
    following: tuple


def replay(s, tables, flips=()):
    """The table sequence enters only the initial row. Site edits are optional."""
    tables = tuple(tables)
    flips = frozenset(flips)
    if any(k < 0 or k >= len(tables) for k in flips):
        raise ValueError("choose a zero-based gate within the replay")
    row = window(s, tables)
    word = packed(row.data)
    for k in range(len(tables)):
        offset = -row.start - 120*k
        inputs = _state(word, offset)
        first = _read(word, offset)
        word = evolve(word, 5)
        if k in flips:
            word ^= 1 << offset
        late = (word >> offset) & 1, (word >> (offset+4)) & 1
        word = evolve(word, 12)
        sender = _read(word, offset-26)
        word = evolve(word, 45)
        preload = _read(word, offset-120)
        word = evolve(word, 13)
        yield Reading(75*k, -45*k, inputs, first, late, sender, preload,
                      _read(word, offset-120), _state(word, offset-120))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=pair, help="initial control and data bits")
    parser.add_argument("tables", nargs="*", type=table, help="0 pair then 1 pair")
    parser.add_argument("--loop", type=int, help="replay this many eight-gate groups")
    parser.add_argument("--flip", type=int, action="append", help="flip this gate's NAND cell")
    args = parser.parse_args()
    if args.loop is not None and (args.tables or args.loop < 1):
        parser.error("supply a positive loop count without other instructions")
    program = UNIT*args.loop if args.loop else tuple(args.tables)
    if not program:
        parser.error("supply a program or use --loop")
    try:
        print(" gate  tick   site  in  first  late  send  load  write  next")
        for k, e in enumerate(replay(args.inputs, program, args.flip or ())):
            print(f"{k:5} {e.tick:5} {e.site:6}  {_show(e.inputs)}     {_show(e.first)}"
                  f"    {_show(e.late)}    {_show(e.sender)}    {_show(e.preload)}"
                  f"     {_show(e.destination)}    {_show(e.following)}")
    except ValueError as exc:
        parser.error(str(exc))
