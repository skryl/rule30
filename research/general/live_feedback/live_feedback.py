"""Two adaptive reads and a programmable two-bit circuit in Rule 30."""

import argparse
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.general.echo_path.echo_path import _bits, _state
from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import pair
from research.general.rule30.rule30 import Row
from research.general.wave_archive.wave_archive import DOCK, PERIOD, TERMINAL, background
from research.general.wave_tape.wave_tape import _read, _show

# Command triples at the beginning of each instruction.
ROUTES = {
    "I": (0xEB0DB2, 0x07B4, 0x1A58221),
    "L": (0xF8EAFC, 0x07B4, 0x1A58221),
    "S": (0xF8EAE5, 0x4910, 0x077A7A2),
    "U": (0xF8A18C, 0x6235, 0x1911851),
    "M": (0xF8A193, 0x0248, 0x009A7A2),
}
ACTIONS = {"I": (0, 1, 2, 3), "L": (1, 0, 2, 3), "S": (0, 2, 1, 3),
           "U": (0, 1, 3, 2), "M": (1, 1, 2, 3)}
GATE = (2, 3, 3, 0)  # NAND and XOR


def _programs():
    initial = ACTIONS["I"]
    todo = deque([initial])
    paths = {initial: ""}
    while todo:
        before = todo.popleft()
        for name, action in ACTIONS.items():
            after = tuple(action[i] for i in before)
            if after not in paths:
                paths[after] = paths[before] + name
                todo.append(after)
    return {a: "SS" + path.ljust(11, "I") for a, path in paths.items()}


PROGRAMS = _programs()


def _commands(ops):
    terminal = (TERMINAL, 24, 15)
    for op in ops:
        a, b, c = ROUTES[op]
        yield from ((a, 24, 17), (b, 22, 14), (c, 26, 15), terminal, terminal,
                    (0x9370, 18, 11), terminal, terminal, (0x3FBF53A9, 30, 18), terminal)


def _byte(boundary, value):
    for i in range(7, -1, -1):
        cell = ((value >> i) & 1) ^ int(bool(boundary & 3))
        boundary = (boundary << 1) | cell
    return boundary & 255


# Inverting one update from right to left needs only two adjacent bits.
_BYTE = tuple(_byte(h, v) for h in range(4) for v in range(256))


def _back(target, width, right):
    data = bytearray(target.to_bytes((width+7)//8, "little"))
    for i in range(len(data)-1, -1, -1):
        data[i] = right = _BYTE[((right & 3) << 8) | data[i]]
    return int.from_bytes(data, "little")


def _prepend(target, size, command):
    bits, width, ticks = command
    ends = []
    right = bits
    for _ in range(ticks):
        ends.append(right & 3)
        right ^= (right >> 1) | (right >> 2)
    pad = (-size) % 8
    target <<= pad
    for right in reversed(ends):
        target = _back(target, size + pad, right)
    return (bits << size) | (target >> pad)


@lru_cache(maxsize=32)
def _prefix(ops, size):
    n = size - 240*len(ops)
    if n < 0:
        raise ValueError("insufficient space for command words")
    word = 0
    if n:
        head, ring = background()
        word = int((head + ring*(1+n//PERIOD))[:n], 2)
    for cmd in reversed(list(_commands(ops))):
        word = _prepend(word, n, cmd)
        n += cmd[1]
    return format(word, f"0{size}b")[::-1] if size else ""


def seed(s, ops):
    """The full finite program and the period-2661 field."""
    size = DOCK+64+PERIOD*len(ops)
    _, ring = background()
    return Row(_prefix(ops, size) + _bits(s), -size, ring[64:]+ring[:64], "0")


def window(s, ops):
    """Closure of the readouts under the causal cones ending on this program."""
    size = 240*len(ops)
    return Row(_prefix(ops, size) + _bits(s), -size)


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    inputs: tuple
    early: tuple
    late: tuple
    chosen: int
    sent: int
    preload: tuple
    destination: tuple
    following: tuple


def replay(s, ops, flips=()):
    """Only the initial row depends on the instructions. Edits are optional."""
    flips = frozenset(flips)
    if any(i < 0 or i >= len(ops) for i in flips):
        raise ValueError("edit index outside program")
    row = window(s, ops)
    word = packed(row.data)
    for i in range(len(ops)):
        j = -row.start - 240*i
        inputs = _state(word, j)
        early = _read(word, j)
        k = 0 if early[1] else 4
        word = evolve(word, 5)
        if i in flips:
            word ^= 1 << (j+k)
        late = ((word >> j) & 1, (word >> (j+4)) & 1)
        word = evolve(word, 12)
        sent = (word >> (j-24)) & 63
        word = evolve(word, 120)
        pre = _read(word, j-240)
        word = evolve(word, 13)
        yield Event(150*i, -90*i, inputs, early, late, k, sent, pre,
                    _read(word, j-240), _state(word, j-240))


def parse(text):
    if len(text) != 4 or set(text) - set("0123"):
        raise argparse.ArgumentTypeError("use four digits from 0 through 3")
    return tuple(map(int, text))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=pair, help="initial control and data bits")
    parser.add_argument("maps", nargs="*", type=parse, help="successors for 00 01 10 11, e.g. 2330")
    parser.add_argument("--rounds", type=int, help="repeat the NAND and XOR map this many times")
    parser.add_argument("--first", type=int, action="append", help="flip first selected pulse on round")
    parser.add_argument("--second", type=int, action="append", help="flip second selected pulse on round")
    args = parser.parse_args()
    if args.rounds is not None and (args.maps or args.rounds < 1):
        parser.error("use a positive round count without other instructions")
    actions = [GATE]*args.rounds if args.rounds else args.maps
    if not actions:
        parser.error("supply maps or use --rounds")
    flips = [13*i for i in args.first or ()] + [13*i+1 for i in args.second or ()]
    program = "".join(PROGRAMS[a] for a in actions)
    try:
        events = list(replay(args.inputs, program, flips))
    except ValueError as exc:
        parser.error(str(exc))
    print("round   tick  input    first site/bit  second site/bit   next")
    for k in range(len(actions)):
        a, b = events[13*k:13*k+2]
        c = events[13*k+12]
        one, two = a.late[a.chosen//4], b.late[b.chosen//4]
        print(f"{k:5} {a.tick:6}     {_show(a.inputs)}"
              f" {a.site+5+a.chosen:13}/{one} {b.site+5+b.chosen:14}/{two}"
              f"     {_show(c.following)}")
