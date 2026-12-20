"""Watch an upper digit update on the ordinary Visit input.

Two residue classes produce the same raw launcher with opposite arguments.
The marker reads the next two binary digits and controls a carry into the
second. The final western suffix alone also determines the incoming sum.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WHICH = (2375, 272)
LOW = (0x6D4F9903, 0x6D4FB117)
SOCKET = 0x1B53E


def data(s):
    return "202001220"+str(s)+"212"


def unscan(word, raw, width):
    """Invert a known chronological word on the observed prefix only."""
    for p in reversed(word):
        x = 0
        for i in range(width):
            trit = (1 << int(p))-1
            x |= (raw ^ ((x << 1) | (x << 2) | trit)) & (1 << i)
        raw = x
    return raw


def decode(suffix, width, digits):
    """Read the sum modulo 2^digits from the exit suffix at ray n+31."""
    if width < 5 or 31+width <= max(visit.taps(3, 1, digits), default=0):
        raise ValueError("insufficient raw suffix")
    s = suffix & 1
    earlier = unscan(data(s), suffix, width)
    x = unscan(visit.Z[:10], (earlier << 31) | LOW[s], width+31)
    return visit.decode(3, 1, digits, x)


@lru_cache(maxsize=1)
def checkpoints():
    """The 512 independent 36-bit lanes in the Lean period certificate."""
    x = 46
    states = []
    for a in range(32768):
        if a % 64 == 0:
            states.append(x)
        x = visit.feed(x, visit.Q) & ((1 << 36)-1)
    if x != 46:
        raise AssertionError("bad visit period")
    return tuple(states)


def prefix(i, a):
    """Trim only unqueried western rays, leaving exactly 36 western cells."""
    x = checkpoints()[(a % 32768)//64]
    for _ in range(a % 64):
        x = visit.feed(x, visit.Q) & ((1 << 36)-1)
    n = visit.port(i)
    row = visit.input(i, 0, 3, 1)
    return Row(f"{x:036b}" + row.data[-n:], 1-n-36)


@dataclass(frozen=True)
class Report:
    selector: int
    socket: int
    marker: str
    gate: int
    operand: int
    output: int
    inverted_high: int
    suffix: int
    retained: int | None


def replay(i, a, *, digits=15, flip=False, trim=False, backend="auto"):
    """The default builds the full original finite input with blank tails.

    trim=True skips building rays west of n+35. This is sufficient through
    digit 14 of A and does not affect any ray sampled in that case.
    """
    if min(i, a, digits) < 0 or (a+17+i) % 8192 not in WHICH:
        raise ValueError("require i,a,digits >= 0 and (a+17+i)%8192 in (2375,272)")
    if trim and digits > 15:
        raise ValueError("request at most 15 sum digits on the trimmed row")
    n, t = visit.port(i), visit.time(i)
    row = prefix(i, a) if trim else visit.input(i, a, 3, 1)
    width = max(5, max(visit.taps(3, 1, digits), default=0)-30)
    queries = [(t+10, t+10-n-30, 18)]
    for j in range(10, 23):
        queries.append((t+j, t+j-n-30, 2))
        if j == 20:
            queries.append((t+j, t+j-n-34, 4))
        if j in (21, 22):
            queries.append((t+j, t+j-n-35, 1))
    queries.append((t+23, t+23-n-30-width, width))
    change = (t+10, t+10-n-13) if flip else None
    engine, words = sample(row, queries, backend, flip=change)
    values = iter(int(w, 2) for w in words)
    plate = next(values)
    marker = ""
    for j in range(10, 23):
        marker += str(min(next(values), 2))
        if j == 20:
            pins = next(values)
        if j == 21:
            high = next(values)
        if j == 22:
            inv = next(values)
    suffix = next(values)
    return engine, Report(
        plate & 1, plate >> 1, marker, pins & 1,
        (pins >> 2 & 1) | (high << 1),
        (1 ^ (pins >> 3)) | ((suffix >> 4 & 1) << 1),
        inv, suffix, None if flip else decode(suffix, width, digits),
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--east", type=int, default=5)
    parser.add_argument("--west", type=int, default=2353)
    parser.add_argument("--digits", type=int, default=15)
    parser.add_argument("--trim", action="store_true")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, r = replay(args.east, args.west, digits=args.digits, flip=args.flip,
                       trim=args.trim, backend=args.backend)
    print(engine, r)


if __name__ == "__main__":
    main()
