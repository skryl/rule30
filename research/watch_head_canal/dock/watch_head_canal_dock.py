"""Two and three active moving Queue taps meeting one stationary detector."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, SAFE, verify_safe
from research.watch_head_canal.direct.watch_head_canal_direct import undo
from research.watch_head.sentry.watch_head_sentry import tick

PROGRAM = Program(("0", "1"))
DETECTOR = "011010111010000"
MASK = (1 << len(DETECTOR))-1
PATTERN = int(DETECTOR[::-1], 2)
OFFSETS = (0, 432, 28080)


def tape(word, n=0):
    if n < 0 or not 1 <= len(binary(word)) <= 3:
        raise ValueError("expected one to three letters and nonnegative padding")
    return "1"+"0".join(word)+"0"*n


def opening(m, n):
    return 2+(8 << (6*m+3*n))


def walk(z, t):
    for _ in range(t):
        z ^= (z >> 1) | (z >> 2)
    return z


@lru_cache(None)
def table(m):
    """Get the packed certificate from the checked Lean module."""
    if not 1 <= m <= 3:
        raise ValueError("no certificate")
    if m == 1:
        return 1495
    path = REPO_ROOT.joinpath("Rule30")
    path /= "WatchHeadCanalDock"+("Word" if m == 3 else "Table")+".lean"
    text = path.read_text()
    match = re.search(r"^def start(?: : Nat)? := (0x[0-9a-f]+)$", text, re.MULTILINE)
    if match is None:
        raise AssertionError("missing certificate")
    return int(match.group(1), 16)


@lru_cache(None)
def verify_table(m):
    verify_safe()
    start = table(m)
    gap = OFFSETS[m-1]
    if start.bit_length() != gap+11 or start >> gap != 1495:
        raise AssertionError("wrong upper word")
    if m > 1 and start >> (gap-OFFSETS[m-2]) != table(m-1):
        raise AssertionError("suffix changed")
    y = start
    for t in range(gap):
        if y >> (gap-t) & MASK == PATTERN:
            raise AssertionError(("early reference contact", t))
        y = walk(y, 1)
    if y & MASK != PATTERN+1:
        raise AssertionError("wrong terminal aperture")
    possible = SAFE
    for p in range(4):
        c = CLOCK >> p & 1
        possible = {tick(x | b << 11, c) % 2048 for x in possible for b in (0, 1)}
    if y >> 1 & 2047 not in possible:
        raise AssertionError("missing lock")
    if walk(start, 2 << (6*m-2)) != start ^ 1:
        raise AssertionError("wrong dyadic address")
    if m > 1:
        verify_table(m-1)


def patch(word, n=0):
    """Literal initial data above the lowest tap, in increasing site order.

    This truncates the west only for samples through the last contact.
    The full placement in Lean supplies the permanent negative continuation.
    """
    tape(word, n)
    m = len(word)
    verify_table(m)
    gap = OFFSETS[m-1]
    t = opening(m, n)
    if t % (4 << (6*m-2)) != 2:
        raise AssertionError("wrong initial age")
    z = undo(table(m), 2)
    for j, b in enumerate(word):
        z ^= int(b) << (gap-OFFSETS[j])
    return Row(f"{z:b}"[::-1], -t-gap)


@dataclass(frozen=True)
class Visit:
    command: int
    tick: int
    address: int
    cell: int
    word: str


def verify(word, n=0):
    row = patch(word, n)
    m = len(word)
    first = opening(m, n)
    source = tape(word, n)
    age = launch(0, source)
    states = list(PROGRAM.states(source, len(source)+1))
    packed = int(row.data[::-1], 2)
    if packed >> (OFFSETS[m-1]+7) != 11 or walk(11, 1) >> 1 & 3 != 2:
        raise AssertionError("wrong table")
    visits = []
    for j, b in enumerate(word):
        k = 2*j+1
        address = 3*k+1
        phase, live = states[k]
        t = 2*(launch(3*k, live)-age)
        if t != first+OFFSETS[j] or phase != 1 or live[0] != b:
            raise AssertionError("wrong command")
        high = packed >> (-t-row.start)
        p = 2 << address
        if walk(high, p) != high ^ 1:
            raise AssertionError("wrong moving tap")
        at = walk(high, t % (2*p))
        pattern = f"{at & MASK:015b}"[::-1]
        if (at & MASK) != (PATTERN | (b == "0")):
            raise AssertionError("wrong detector")
        visits.append(Visit(k, t, address, at & 1, pattern))
        if b == "1":
            return visits
    if states[-1][1] or any(p == 1 and w.startswith("1") for p, w in states):
        raise AssertionError("unexpected late mark")
    return visits


def replay(word, flip=None, backend="auto"):
    """Direct all-tick replay for the two-letter placement."""
    if len(word) != 2:
        raise ValueError("expected two letters")
    row = patch(word)
    end = -row.start
    name, data = sample(row, ((i, 0, 15) for i in range(end+1)), backend, flip=flip)
    first = next((i for i, v in enumerate(data) if v == DETECTOR), None)
    return name, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="001")
    parser.add_argument("--padding", type=int, default=0)
    parser.add_argument("--ordinary", action="store_true")
    args = parser.parse_args()
    for v in verify(args.word, args.padding):
        print(v)
    if args.ordinary:
        for b in ("00", "01", "10", "11"):
            print(b, replay(b))
