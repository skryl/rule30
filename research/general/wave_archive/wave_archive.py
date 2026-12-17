"""Continue a finite wave tape into unbounded copies of its computed answer."""

import argparse
from functools import lru_cache

from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import pair
from research.general.rule30.rule30 import Row
from research.general.target_switch.target_switch import packet
from research.general.wave_tape.wave_tape import COMMANDS, WIDTH, TICKS, _read, _round, _show, records

DOCK = 1900
PERIOD = 2661
TERMINAL = 0xED0076


@lru_cache(maxsize=1)
def background():
    """Moving left from site -1, return the entry region and repeating part."""
    window = TERMINAL
    word = format(window, "024b")
    for _ in range(DOCK+2*PERIOD-len(word)):
        bit = (evolve(window << 1, 15) ^ (window >> 23)) & 1
        word += str(bit)
        window = ((window << 1) | bit) & ((1 << 30)-1)
    assert word[DOCK:DOCK+PERIOD] == word[DOCK+PERIOD:]
    return word[:DOCK], word[DOCK:DOCK+PERIOD]


def padded(pairs):
    pairs = tuple(pairs)
    return pairs + ((1, 1),)*(2*(len(pairs) % 3))


@lru_cache(maxsize=64)
def prefix(commands, size):
    """Invert the designated left prefix of the assembled program."""
    count = size-WIDTH*len(commands)
    if count < 0:
        raise ValueError("too few cells for this program")
    head, ring = background()
    word = int((head+ring*(1+count//PERIOD))[:count] or "0", 2)
    mask = (1 << (2*TICKS))-1
    for p in reversed(commands):
        target, word = word, COMMANDS[p]
        for j in reversed(range(count)):
            cell = (evolve((word & mask) << 1, TICKS) ^ (target >> j)) & 1
            word = (word << 1) | cell
        count += WIDTH
    return format(word, f"0{size}b")[::-1] if size else ""


def seed(uv, pairs):
    """Full finite patch with the period-2661 tail used only by this construction."""
    commands = padded(pairs)
    size = DOCK+64+PERIOD*(len(commands)//3)
    _, ring = background()
    return Row(prefix(commands, size) + packet(*uv), -size, ring[64:]+ring[:64], "0")


def window(uv, pairs, copies):
    commands = padded(pairs)
    size = WIDTH*len(commands)+24*copies
    return Row(prefix(commands, size) + packet(*uv), -size)


def replay(uv, pairs, copies, flip=False):
    """First run all wave commands, then read the preloads and terminal copies."""
    if uv == (0, 0):
        raise ValueError("use a live input 01, 10 or 11")
    if copies < 1:
        raise ValueError("expected a positive number of copies")
    pairs = tuple(pairs)
    if flip and (uv[0] != 1 or not pairs or pairs[0][1] != 1):
        raise ValueError("this diagnostic requires input 1V and initial preload A1")
    row = window(uv, pairs, copies)
    state = packed(row.data)
    offset = -row.start
    commands = padded(pairs)
    events = []
    archive = []
    for k in range(len(commands)):
        flags = "00001" if flip and k == 0 else "00000"
        state, event = _round(state, k, offset, flags)
        events.append(event)
        offset -= WIDTH
    for _ in range(copies):
        offset -= 24
        state = evolve(state, 2)
        preload = _read(state, offset)
        state = evolve(state, 13)
        archive.append((preload, _read(state, offset)))
    return events, archive


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("uv", type=pair)
    parser.add_argument("pairs", nargs="*", type=pair)
    parser.add_argument("--records", action="store_true", help="expand (selector, change) records")
    parser.add_argument("--flip", action="store_true", help="flip site -7 just at tick 23")
    parser.add_argument("--copies", type=int, default=8)
    args = parser.parse_args()
    ps = records(args.pairs) if args.records else args.pairs
    try:
        events, archive = replay(args.uv, ps, args.copies, args.flip)
        n = len(events)
        print(" tick  site  load  copy")
        for j, (load, copy) in enumerate(archive, 1):
            print(f"{50*n+15*j:5} {-30*n-9*j:5}    {_show(load)}    {_show(copy)}")
    except ValueError as exc:
        parser.error(str(exc))
