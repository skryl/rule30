"""A regenerating Rule 30 bit, with kill, propagate and generate commands."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK
from research.hidden_tile.curtain.hidden_tile_curtain import SEAM
from research.hidden_tile.register.hidden_tile_register import DRIVE, MARKER, TAG
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

IDLE = "".join(str(x & 3) for x in CLOCK)
PAIRS = (0xE65B3339833633036E663B33, 0xE65B33036E60CD66CD8D8DB0)
PATCH = tuple(f"{a:065b}"[::-1] for a in (0x9F561A498C949E2B, 0x855DE93AAD1AF430))
LINE = tuple(WORDS[0] * 3 + pack[:828] for pack in BLOCKS)
COMMANDS = {"K": (0, 1), "P": (0, 0), "G": (1, 0), "X": (1, 1)}


def addends(a, b):
    """One command per bit pair, least significant first."""
    if len(binary(a)) != len(binary(b)):
        raise ValueError("equal widths required")
    return "".join("KPG"[int(x) + int(y)] for x, y in zip(a[::-1], b[::-1]))


def _relay(data, clear):
    clock = "".join(str((PAIRS[clear] >> (2 * t)) & 3) for t in range(48))
    for start in (34, 17, 0):
        segment = clock[start:start + 17]
        data = _inverse(data, len(segment), segment.ljust(17, "0"))
    return data + PATCH[clear]


def _timing(count):
    n = 913 * count + 5
    return n, 10 * n - 9, 68 * n + 10


@lru_cache(maxsize=4)
def _terminal(count):
    n, j, end = _timing(count)
    target = _stripe(-198, -194) + MARKER[:-1]
    tape = _inverse(target, 1, "00") + "001"
    cold = (WORDS[0] * (3 * n + 1))[-(78 * n + 1):]
    data = _inverse(tape, end, DRIVE) + cold
    if len(data) - 202 - 4 * end != j:
        raise AssertionError("bad terminal extent")
    return data


def install(commands):
    if not isinstance(commands, str) or set(commands) - set(COMMANDS):
        raise ValueError("expected commands from K, P, G, X")
    count = len(commands)
    _, j, end = _timing(count)
    data = _terminal(count)
    for command in reversed(commands):
        bit, clear = COMMANDS[command]
        data = _inverse(_relay(data, clear), 782, IDLE) + LINE[bit]
    start = -202 - 4 * (end + 830 * count)
    if start + len(data) != j + 141 * count:
        raise AssertionError("bad initial extent")
    return Row(data + SEAM, start, "01", WORDS[0])


@dataclass(frozen=True)
class Result:
    states: tuple[int, ...]
    arrivals: tuple[int, ...]
    read: int
    reports: tuple[int, ...]


def replay(commands, *, extra=18, backend="auto"):
    row = install(commands)
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    count = len(commands)
    _, j, end = _timing(count)
    read = 830 * count + end + 1
    windows = [(t, -194, 195) for t in range(read + extra + 1)]
    states = [0]
    arrivals = []
    probes = []
    for i in range(count + 1):
        t = 830 * i
        site = j + 141 * (count - i)
        delay = 17 * states[-1]
        arrivals.append(t + delay)
        probes.append((t + delay, site + delay, TAG))
        if i < count:
            bit, clear = COMMANDS[commands[i]]
            probes.append((t, site - 906, LINE[bit]))
            probes.append((t + 782, site - 189, PATCH[clear]))
            states.append(0 if clear else states[-1] | bit)
    for t, left, data in sorted(probes, reverse=True):
        windows.insert(t, (t, left, len(data)))
    name, samples = sample(row, windows, backend)
    for t, left, data in sorted(probes):
        got = samples.pop(t)
        if got != data:
            raise AssertionError(("bad stage", t, left, data[:72], got[:72]))
    hits = tuple(t for t, s in enumerate(samples) if s[:193] == MARKER)
    if int(samples[read - 2][194]) != states[-1] or int(samples[read - 1][193]) != states[-1]:
        raise AssertionError("bad final write")
    if hits != (read,) * states[-1]:
        raise AssertionError(("bad output", hits))
    return name, Result(tuple(states), tuple(arrivals), read, hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="commands or first addend")
    parser.add_argument("--add", help="second addend")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    commands = args.word if args.add is None else addends(args.word, args.add)
    print(commands, *replay(commands, backend=args.backend))
