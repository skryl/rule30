"""An equal-population result selects one literal cell of a stationary alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.hidden_tile.overview.hidden_tile import WORDS, _BACK
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, HEADER, PIN
from research.hidden_tile.difference.hidden_tile_difference import END, stop
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

MARKER = "000000"


def target(a, b):
    return "10"+f"{(25365 ^ (16*a) ^ (2048*b)):018b}"[::-1]


def _python(ticks, a, b):
    width = 20+3*ticks
    z = int(target(a, b), 2)
    cells = bytearray((z & 255, (z >> 8) & 255, 0xa0 | (z >> 16)))
    cells += bytearray([0xaa]) * max(0, (width+7)//8-3)
    for t in reversed(range(ticks)):
        pair = CLOCK[t % 17] & 3
        for i, c in enumerate(cells):
            cells[i], pair = _BACK[pair][c]
    return "".join(f"{b:08b}" for b in reversed(cells))[-width:]


@lru_cache(maxsize=8)
def stripe(ticks, a, b):
    if not PIN.is_file():
        return _python(ticks, a, b)
    clock = "".join(str(c & 3) for c in CLOCK)
    return run([PIN, "--load"], input=f"{ticks} {clock} {target(a,b)}\n", text=True,
               capture_output=True, check=True).stdout.strip()


def encode(w, a, b):
    k = len(w)*len(w)//2
    w = "".join(str(int(u == v)) for u in binary(w) for v in w)
    t = stop(len(binary(w)), k)
    data = "".join(BLOCKS[int(c)] for c in reversed(w))
    patch = stripe(t, a, b)+END+WORDS[0]*(51*k)+data+HEADER
    return Row(patch, -4*t-34, "01", WORDS[0])



def due(a, b, s, f):
    if a and b:
        return 24 if s or f else 18
    if a:
        return 24 if s ^ f else 22
    if b:
        return 20 if s ^ f else 21
    return 25


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    date: int
    contact: tuple[int, int, int]
    first: int | None
    single: tuple[int | None, ...]


def replay(w, a, b, backend="auto", all_flips=False):
    row = encode(w, a, b)
    n = len(w)**2
    t = stop(n, n//2)
    s = int(w.count("0") != w.count("1"))
    positions = (-28, -21, -9)
    machine, entries = sample(row, [(t, i, 1) for i in positions], backend)
    contact = tuple(map(int, entries))
    if contact != (1-a, b, s):
        raise AssertionError(("wrong contact", contact))

    def check(l, r, f):
        changes = tuple((t, i) for i, q in zip(positions, (l, r, f)) if q)
        _, hit = first(row, MARKER, t+32, backend, site=-14, flips=changes)
        expected = t+due(a ^ l, b ^ r, s, f) if (a ^ l, b ^ r)[s ^ f] else None
        if hit != expected:
            raise AssertionError((w, a, b, l, r, f, hit, expected))
        if hit is None:
            cells = sample(row, [(t+32, -32, 19)], backend, flips=changes)[1][0]
            if cells != "10"*9+"1":
                raise AssertionError(("missing lock", cells))
        return hit

    ordinary = check(0, 0, 0)
    single = (check(1, 0, 0), check(0, 1, 0), check(0, 0, 1))
    if all_flips:
        for mask in ((1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)):
            check(*mask)
    return Result(machine, len(row.data), t, contact, ordinary, single)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    for arg in "ab":
        parser.add_argument(arg, type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all-flips", action="store_true")
    print(replay(**vars(parser.parse_args())))
