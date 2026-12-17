"""Compare two independently placed defects on a single period-533 medium."""
from argparse import ArgumentParser
from dataclasses import dataclass
from operator import eq, ne, gt

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import WALL, PACKET, SAFE

# Zero-based physical coordinates, including the 0,1 detector.
# Each row gives the port positions, then the probe tick and position.
PLACEMENT = {"eq": (47, 58, 46, 41), "ne": (25, 32, 61, 19), "gt": (55, 61, 151, 15)}
# Local pulse or lock certificates for m<n, m=n and m>n.
# Each pair is (ordinary, diagnostic).
STOPS = {"eq": ((299, 154), (154, 195), (312, 180)),
         "ne": ((115, 91), (104, 154), (115, 91)),
         "gt": ((234, 193), (260, 193), (206, 208))}


def encode(op, m, n):
    if op not in PLACEMENT or min(m, n) < 0:
        raise ValueError("expected eq, ne or gt and two natural numbers")
    left, right = PLACEMENT[op][:2]
    field = list(WALL[::-1]*(max(m, n)+1))
    for j in (533*m+left-1, 533*n+right-1):
        field[j] = str(1-int(field[j]))
    return Row("".join(field), 1, WALL, WALL[::-1])


@dataclass(frozen=True)
class Run:
    engine: str
    pin: tuple
    launched: bool
    local: int
    first: int | None
    through: int


def replay(op, m, n, *, edit=False, backend="auto"):
    x = encode(op, m, n)
    k = min(m, n)
    _, _, tick, spot = PLACEMENT[op]
    pin = (tick, 533*k+spot, 1)
    target = {"eq": eq, "ne": ne, "gt": gt}[op](m, n)
    local = STOPS[op][1+(m > n)-(m < n)][int(edit)]
    high = target != edit
    check = (local, 533*k+1, 16 if high else 11)
    end = 1677*k+360
    samples = [(t, 0, 2) for t in range(end+1)]
    windows = sorted(samples + [pin, check])
    engine, reports = sample(x, windows, backend, flip=pin[:2] if edit else None)
    values = dict(zip(windows, reports, strict=True))
    word = int(values[check][::-1], 2)
    if values[pin] != str(int(not target)) or not (word == PACKET if high else word in SAFE):
        raise AssertionError((pin, values[pin], check, word))
    first = next((t for t, i, w in samples if values[t, i, w] == "01"), None)
    if first != (local+1677*k if high else None):
        raise AssertionError((op, m, n, edit, first))
    return Run(engine, (*pin[:2], int(values[pin])), high, local, first, end)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("op", choices=PLACEMENT)
    cli.add_argument("m", type=int)
    cli.add_argument("n", type=int)
    cli.add_argument("--edit", action="store_true")
    args = cli.parse_args()
    print(replay(args.op, args.m, args.n, edit=args.edit))
