"""Observe one-hot output and edit one generated pulse in a second run.

This builds only the necessary prefix of the infinite stock. Each
operation uses 4776 initial cells per observed slot. Trimming western
cells outside the backward light cones leaves every sample unchanged.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.lamp_stop.octave import LANE, OPS, PARTS, cap, cost, pair, plate
from research.general.lamp_stop.octave_compiler import program
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse


PULSE = ("s34", "s34", "s01", "s12", "s23", "r345", "s56", "s67")
BANK = PULSE*8


@cache
def clock(part):
    p = LANE[PARTS[part][0]][0]
    return "".join(str(pair(p+13+t)) for t in range(cost(part)))


def prefix(ops):
    """Use only the 1194-cell increments needed for the requested slots."""
    if not PIN.is_file():
        raise ValueError("build hidden_tile_pin first")
    data = ""
    for op in reversed(ops):
        for k in reversed(OPS[op]):
            if data:
                data = _inverse(data, cost(k), clock(k))[-len(data):]
            data += f"{plate(k):01194b}"[::-1]
    return data


def points(n):
    for k in range(8):
        slot = 184*n+8*k
        yield 3552*slot+63, -1224*slot-4, 1


def mark(i):
    return "".join(str(int(j == i)) for j in range(8))


@dataclass(frozen=True)
class Trace:
    engine: str
    width: int
    edit: tuple[int, int]
    ordinary: tuple[str, ...]
    changed_later: tuple[str, ...]


def replay(initial, table, rounds=1, *, backend="auto"):
    if not EXE.is_file():
        raise ValueError("build orbit_fast first")
    if initial not in range(8) or rounds < 1:
        raise ValueError("expected state 0 through 7 and at least one transition")
    commands = (BANK+program(table))*rounds+BANK
    data = prefix(commands)
    row = Row(data+f"{cap(initial):0305b}"[::-1], -len(data), "0", "0")
    windows = [pt for n in range(rounds+1) for pt in points(n)]
    edit = windows[initial][:2]
    engine, samples = sample(row, windows, backend)
    observed = tuple("".join(samples[k:k+8]) for k in range(0, len(samples), 8))
    _, changed = sample(row, windows[8:], backend, flip=edit)
    altered = tuple("".join(changed[k:k+8]) for k in range(0, len(changed), 8))
    if observed[0] != mark(initial):
        raise AssertionError(("initial", observed[0]))
    i, j = initial, (initial+1) % 8
    for n in range(rounds):
        i, j = table[i], table[j]
        if observed[n+1] != mark(i) or altered[n] != mark(j):
            raise AssertionError((n, i, j, observed[n+1], altered[n]))
    return Trace(engine, len(data), edit, observed, altered)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", type=int, nargs="?", default=7)
    parser.add_argument("table", nargs="?", default="12345670")
    parser.add_argument("--rounds", type=int, default=1)
    args = parser.parse_args()
    print(replay(args.initial, tuple(map(int, args.table)), args.rounds))
