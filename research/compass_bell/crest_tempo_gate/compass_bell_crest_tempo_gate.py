"""A conditional Rule 30 scan with a stationary six-zero detector."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_five.compass_bell_crest_five import cells
from research.compass_bell.crest_pivot.compass_bell_crest_pivot import MARKER
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import dock
from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

PACKETS = (16527, 49295)
REGISTERS = (636, 892)


def pin(n, width):
    return "".join(str((n >> (2*t)) & 3) for t in range(width)).ljust(17, "0")


def finite(word):
    k = len(binary(word))
    data = _inverse(dock(10*k+91, 0, 1), 10, pin(210331, 10))+cells(10, 675)
    for b in reversed(word):
        data = _inverse(data, 9, pin(0x33363, 9))+cells(16, PACKETS[int(b)])
    if len(data)+10 != 26076+2863*k:
        raise AssertionError("incorrect patch size")
    return Row(data+cells(10, REGISTERS[1]), 964+107*k-len(data), "01", WORDS[0])


@lru_cache(maxsize=1)
def stock():
    z = w = PACKETS[1]
    for _ in range(793-16):
        z <<= 1
        out = z
        for _ in range(9):
            out ^= (out >> 1) | (out >> 2)
        z |= (out ^ (z >> 16)) & 1
        z %= 1 << 18
        w = 2*w+(z & 1)
    value = cells(793, w)
    if value[:18] != value[647:665]:
        raise AssertionError("bad overlap")
    return value


def periodic(state):
    data = stock()
    return Row(data+cells(10, REGISTERS[state]), -793, data[:647][::-1], "0")


def scan(word):
    k = 0
    while k < len(word):
        yield k
        k += 1+int(word[k])
    if k == len(word):
        yield k


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    steps: int
    prompts: int
    state: int
    first: int | None
    periodic: bool


def check(row, j, word, state, backend, command=None, control=None):
    k = len(word)
    if any(n is not None and not 0 <= n < k for n in (command, control)):
        raise ValueError("intervention outside scan")
    if command is not None and control is not None:
        raise ValueError("only one intervention is supported")
    change = None
    expected, windows = [], []
    used = 0
    for i, b in enumerate(map(int, word)):
        windows.append((9*i, j-16, 26))
        expected.append(cells(16, PACKETS[b])+cells(10, REGISTERS[state]))
        if command == i:
            change = (9*i, j-1)
            b ^= 1
        if control == i:
            change = (9*i, j+8)
            state ^= 1
        used += state
        state = 1-(state & b)
        j -= 7
    windows.append((9*k, j, 10))
    expected.append(cells(10, REGISTERS[state]))
    name, actual = sample(row, windows, backend, flip=change)
    if actual != expected:
        raise AssertionError(("incorrect gate", next(i for i in range(k+1) if actual[i] != expected[i])))
    return name, used, state, change


def replay(word, backend="auto", command=None, control=None):
    row = finite(word)
    k = len(word)
    name, used, state, change = check(row, 964+107*k, word, 1, backend, command, control)
    if change is None:
        visits = list(scan(word))
        if used != len(visits)-state or state != int(k in visits):
            raise AssertionError("scan differs from physical schedule")
    date = 6287+689*k
    _, found = first(row, MARKER, date+12, backend, site=-14, flip=change)
    if found != (date if state else None):
        raise AssertionError(("incorrect stationary report", found))
    if found is None:
        lock = sample(row, [(date+12, -32, 19)], backend, flip=change)[1][0]
        if lock != "10"*9+"1":
            raise AssertionError("missing negative lock")
    return Result(name, len(row.data), k, used, state, found, False)


def repeat(steps, state=1, backend="auto", command=None):
    if steps < 0:
        raise ValueError("negative step count")
    row = periodic(state)
    name, used, end, _ = check(row, 0, "1"*steps, state, backend, command)
    return Result(name, len(row.data), steps, used, end, None, True)


def loop_prefix(word, steps):
    """Reconstruct the exact western light cone of a repeating tape."""
    if not binary(word) or steps < 0:
        raise ValueError("expected a nonempty cycle and nonnegative step count")
    width, ticks = 16*len(word), 9*len(word)
    data = ""
    for b in reversed(word):
        if data:
            data = _inverse(data, 9, pin(0x33363, 9))[27:]
        data += cells(16, PACKETS[int(b)])
    x = int(data[::-1], 2)+(REGISTERS[1] << width)
    mask = (1 << (2*ticks))-1
    extra = bytearray()
    for _ in range(16*steps-width):
        x <<= 1
        out = x
        for _ in range(ticks):
            out ^= (out >> 1) | (out >> 2)
        x |= (out ^ (x >> width)) & 1
        x &= mask
        extra.append(48+(x & 1))
    return extra[::-1].decode()+data


def cyclic(word, steps, state=1, backend="auto", command=None):
    data = loop_prefix(word, steps)
    row = Row(data+cells(10, REGISTERS[state]), -len(data), "0", "0")
    tape = (word*(steps//len(word)+1))[:steps]
    name, used, end, _ = check(row, 0, tape, state, backend, command)
    return Result(name, len(row.data), steps, used, end, None, True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--steps", type=int)
    parser.add_argument("--command", type=int)
    parser.add_argument("--control", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.steps is None:
        if args.word is None:
            parser.error("a finite scan requires a binary word")
        print(replay(args.word, args.backend, args.command, args.control))
    else:
        if args.control is not None:
            parser.error("periodic run takes --steps and optional --command")
        if args.word is None:
            print(repeat(args.steps, backend=args.backend, command=args.command))
        else:
            print(cyclic(args.word, args.steps, backend=args.backend, command=args.command))
