"""Identify a four-bit phase with a fixed lag at site -884."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE
from research.tag_relay_apex.overview.tag_relay_apex_return import board, period, tape, turn

SPINS = 5
LAG = period(SPINS)
CYCLE = 16*LAG
RANK = (15, 10, 2, 7, 3, 0, 9, 14, 13, 11, 5, 6, 12, 8, 4, 1)


def first(i):
    if i not in range(16):
        raise ValueError("expected phase in 0..15")
    return EVENT+LAG*RANK[i]


def identify(t):
    """Use the date of any real 1→0 pair to infer the initial phase."""
    if t < EVENT or (t-EVENT) % LAG:
        raise ValueError("no phase gives a 1→0 pair at that time")
    return RANK.index(((t-EVENT)//LAG) % 16)


def column(i, count, *, right="0", backend="auto"):
    if count < 1:
        raise ValueError("expected a positive number of turns")
    # Include the next 884 western sites so the last reading's entire
    # light cone agrees with the infinite command stream.
    future = tape((SPINS,), backend=backend)[SITE:]
    x = board(i, (SPINS,)*count, future, right=right, backend=backend)
    points = ((t, SITE, 1) for t in range(count*LAG))
    engine, raw = sample(x, points, backend)
    return engine, "".join(raw)


def transitions(trace):
    """Compare every tick. No launch phase or expected sample date is used."""
    down, up = [], []
    for t, (a, b) in enumerate(zip(trace, trace[LAG:])):
        if a != b:
            (down if a == "1" else up).append(t)
    return tuple(down), tuple(up)


def replay(i, turns=16, *, right="0", backend="auto"):
    if turns < 1:
        raise ValueError("expected at least one comparison")
    engine, raw = column(i, turns+1, right=right, backend=backend)
    down, up = transitions(raw)
    expected = tuple(range(first(i), turns*LAG, CYCLE))
    next_high = tuple(range(first(turn(SPINS, i)), turns*LAG, CYCLE))
    if down != expected or up != next_high:
        raise AssertionError((i, down, up, expected, next_high))
    if raw[CYCLE:] != raw[:-CYCLE] or any(identify(t) != i for t in down):
        raise AssertionError("period or label")
    return engine, down, up


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("phase", type=int, choices=range(16))
    cli.add_argument("--turns", type=int, default=16)
    cli.add_argument("--right", default="0")
    args = cli.parse_args()
    engine, down, up = replay(args.phase, args.turns, right=args.right)
    print(engine, args.turns*LAG, "consecutive start times")
    print("1 to 0", down, "0 to 1", up)
    if down:
        print("recovered phase", identify(down[0]))
