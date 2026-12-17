"""A fixed seven-tick receiver with a regenerated request and veto."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.general.watched.watched import tick

WALL = "011010111011110"
HEADER = 226


def encode(data):
    if data < 0:
        raise ValueError("payload must be nonnegative")
    return Row(f"{HEADER + (data << 11):011b}"[::-1], 1, WALL, "0")


def update(x):
    x = tick(0, x)
    for _ in range(6):
        x = tick(1, x)
    return x


def instructions(data, limit):
    """The independent recurrence, including the first accepted request."""
    x = HEADER + (data << 11)
    for k in range(limit):
        if x % 2048 != HEADER:
            raise AssertionError(("missing entrance condition", k))
        yield x
        if (x >> 11) & 7 in (2, 4, 6):
            break
        x = update(x)


@dataclass(frozen=True)
class Observation:
    backend: str
    samples: int
    suppressed: int
    first: int | None
    through: int


def replay(data, limit=600, backend="auto", *, edit=None):
    """Observe every tick, plus the entire growing word at each entrance."""
    row = encode(data)
    if limit < 1:
        raise ValueError("supply a positive sampling limit")
    states = list(instructions(data, limit))
    commands = [(x >> 11) & 7 for x in states]
    flip = None
    if edit is not None:
        if edit not in range(len(states)) or commands[edit] < 2:
            raise ValueError("the chosen round must contain a request")
        flip = (7*edit, 12)
        states = states[:edit+1]
        commands = commands[:edit+1]
        commands[-1] ^= 1
    takes = commands[-1] in (2, 4, 6)
    through = 7*(len(states)-1)+21
    windows = [(t, 0, 2) for t in range(through+1)]
    windows.extend((7*i, 1, len(row.data)+7*i) for i in range(len(states)))
    windows.sort()
    device, strings = sample(row, windows, backend, flip=flip)
    first = None
    for (t, i, _), word in zip(windows, strings):
        if i:
            if int(word[::-1], 2) != states[t//7]:
                raise AssertionError(("incorrect word", t))
        elif word == "01" and first is None:
            first = t
    if first != (through if takes else None):
        raise AssertionError((first, takes, through))
    return Observation(device, len(states), sum(c in (3, 5, 7) for c in commands), first, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=lambda v: int(v, 0), nargs="?", default=518777)
    parser.add_argument("--limit", type=int, default=600)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.payload, args.limit, args.backend, edit=args.edit))
