"""Replay a phase-four Quick seed with a finite cutoff on the left.

Examples:
    python3 -m research quick_cutoff 0x97d --limit 636
    python3 -m research quick_cutoff --check
"""
import argparse
from functools import lru_cache

# Column traces at sites 0, -1, ..., -6. Phase zero is the low bit.
WALL = (127, 192, 159, 16, 151, 92, 241)
LABELS = {0x55 | (0xD3 << 7): 0, 0x55 | (0x3B << 7): 1}


def clock(t, j):
    return (WALL[j] >> ((4 + t) % 8)) & 1


def tick(row, left=0):
    return ((row << 1) | left) ^ (row | (row >> 1))


def safe(seed):
    z = seed
    for t in range(3):
        z = tick(z, clock(t, 0))
    return not (z & 1) and tick(z, 0) & 7 in (0, 3, 7)


@lru_cache(None)
def left_patch(limit):
    """Return lowest site and packed bits through site zero, independent of data."""
    if limit < 0:
        raise ValueError("negative cutoff")
    # At time limit+2 the alternating half-line ends in a 1 at -5.
    y = bytearray([1])
    for t in range(limit + 1, -1, -1):
        current = bytearray([clock(t, 5)])
        right = clock(t, 4)
        y += bytes((0, 1, 0))
        for target in y:
            previous = target ^ (current[-1] | right)
            right = current[-1]
            current.append(previous)
        y = current
    cells = bytearray(reversed(y))
    cells.extend(clock(0, j) for j in range(4, -1, -1))
    lo = -5 - 4 * (limit + 2)
    assert len(cells) == 1 - lo
    return lo, sum(bit << i for i, bit in enumerate(cells))


def compile_row(seed, limit):
    """The tail strictly below lo alternates starting with 0 at lo-1."""
    if seed < 0 or not safe(seed):
        raise ValueError("expected a Safe phase-four seed")
    lo, body = left_patch(limit)
    return lo, body | (seed << (1 - lo))


def replay(seed, limit=636, extra=256):
    """Evolve the actual cells and check against the uninterrupted run."""
    lo, row = compile_row(seed, limit)
    z = seed
    events = []
    for t in range(limit + extra + 1):
        window = row >> (-6 - lo)
        if t <= limit:
            left = sum(clock(t, j) << (6 - j) for j in range(7))
            assert window == left | (z << 7)
            z = tick(z, clock(t, 0))
        if t > limit + 1:
            assert (window >> 1) & 1
        label = LABELS.get(window & 0x7FFF)
        if label is not None:
            assert t <= limit and t % 8 == 4
            events.append((t, label))
        row = tick(row)
    return events


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed", type=lambda x: int(x, 0), nargs="?", default=0x97D)
    p.add_argument("--limit", type=int, default=636)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        cases = 0
        for n in (0, 1, 2, 4, 12, 99, 628, 636):
            for x in range(64):
                if safe(x):
                    replay(x, n)
                    cases += 1
        print(f"{cases} replay checks passed")
    else:
        print(replay(args.seed, args.limit))
