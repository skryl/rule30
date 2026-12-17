"""Two writes and a late control on each preloaded Rule 30 pair."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import pair
from research.general.rule30.rule30 import Row
from research.general.target_switch.target_switch import packet

WIDTH, TICKS = 80, 50
LEFT = format(0x2197, "014b")
COMMANDS = {
    (0, 0): 0x7A486A7BB4C2C3B091BB,
    (0, 1): 0x7A486A7F85ED0E7B4C75,
    (1, 0): 0x7A486A7BC341E84E76E4,
    (1, 1): 0x7A486A7FE5FD2DEF1890,
}


def records(items):
    """Expand a sequence of (selector, change) records into raw preloads."""
    return tuple((c, 1) for a, b in items for c in (a, 1-a, a, a, b, 0, 1))


@lru_cache(maxsize=64)
def prefix(pairs, size):
    """Invert the left region of each instruction in reverse program order."""
    count = size-WIDTH*len(pairs)
    if count < 0:
        raise ValueError("too few cells for this tape")
    word = int((LEFT*(1+count//14))[:count] or "0", 2)
    mask = (1 << (2*TICKS))-1
    for p in reversed(pairs):
        target, word = word, COMMANDS[p]
        for j in reversed(range(count)):
            cell = (evolve((word & mask) << 1, TICKS) ^ (target >> j)) & 1
            word = (word << 1) | cell
        count += WIDTH
    return format(word, f"0{size}b")[::-1] if size else ""


def seed(uv, pairs):
    """The full patch and fixed tails for a finite preloaded word."""
    pairs = tuple(pairs)
    size = 294*len(pairs)
    return Row(prefix(pairs, size) + packet(*uv), -size, LEFT, "0")


def window(uv, pairs, extra=0):
    """Only the cells needed by the packed replay and extra ones on the left."""
    pairs = tuple(pairs)
    if extra < 0:
        raise ValueError("expected a nonnegative number of extra cells")
    size = WIDTH*len(pairs)+extra
    return Row(prefix(pairs, size) + packet(*uv), -size)


def _read(state, offset):
    word = format((state >> offset) & 63, "06b")[::-1]
    if word[1:4] != "111" or word[5] != "1":
        raise ValueError("a packet lost its fixed bits")
    return int(word[0]), int(word[4])


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    data: tuple
    preload: tuple
    first: tuple
    control: int
    second: tuple
    output: tuple


def _round(state, k, offset, flags):
    """The pulse flag is for a receiver whose low input is 1."""
    data = _read(state, offset)
    dest = offset-34
    preload = _read(state, dest)
    l, h, m, c, e = map(int, flags)
    if m and not data[0]:
        raise ValueError("a control flip at +18 requires low input 1")
    state = evolve(state, 15) ^ (l << dest) ^ (h << (dest+4))
    first = _read(state, dest)
    state = evolve(state, 3) ^ (m << (dest+12))
    control = (state >> (dest+12)) & 1
    state = evolve(state, 5) ^ (c << dest) ^ (e << (dest+4))
    second = _read(state, dest)
    state = evolve(state, 27)
    output = _read(state, offset-WIDTH)
    return state, Event(TICKS*k, (TICKS-WIDTH)*k, data, preload,
                        first, control, second, output)


def replay(uv, pairs, flips=None):
    """Simulate one trajectory with optional local diagnostic flips."""
    pairs = tuple(pairs)
    edits = flips or {}
    for k, bits in edits.items():
        if not 0 <= k < len(pairs) or len(bits) != 5 or set(bits)-set("01"):
            raise ValueError("give five flip bits for an existing round")
    row = window(uv, pairs)
    state = packed(row.data)
    for k in range(len(pairs)):
        state, event = _round(state, k, -row.start-WIDTH*k, edits.get(k, "00000"))
        yield event


def stream(v, rounds, flips=None):
    """The recurrent all-11 program agrees with this entire replay window."""
    if rounds < 1:
        raise ValueError("expected a positive number of rounds")
    yield from replay((1, v), ((1, 1),)*rounds, flips)


def _show(p):
    return f"{p[0]}{p[1]}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("uv", type=pair, help="initial pair of controls")
    parser.add_argument("pairs", type=pair, nargs="*", help="destination pairs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--records", action="store_true", help="expand (selector, change) records")
    mode.add_argument("--stream", type=int, metavar="N", help="N rounds from the recurring field")
    parser.add_argument("--at", type=int, default=0, help="zero-based diagnostic round")
    parser.add_argument("--flips", default="00000", help="edits at +15 low/high, +18, +23 low/high")
    args = parser.parse_args()
    if (args.records or args.stream is not None) and args.uv[0] != 1:
        parser.error("records and the recurring stream require low input 1")
    if args.stream is not None and args.pairs:
        parser.error("the stream takes no preload arguments")
    edits = {args.at: args.flips}
    if args.stream is not None:
        events = stream(args.uv[1], args.stream, edits)
    else:
        events = replay(args.uv, records(args.pairs) if args.records else args.pairs, edits)
    print(" tick  site  UV  load  +15  +18  +23  +50")
    try:
        for e in events:
            signal = str(e.control) if e.data[0] else "-"
            print(f"{e.tick:5} {e.site:5}  {_show(e.data)}    {_show(e.preload)}"
                  f"   {_show(e.first)}    {signal}   {_show(e.second)}   {_show(e.output)}")
    except ValueError as exc:
        parser.error(str(exc))
