"""Observe site two of a Switch installation from tick zero."""

from argparse import ArgumentParser

from research.copper.weft.copper_weft import field, interleave, positions
from research.general.orbits.orbits import sample


def onset(values):
    return next((t for t in range(12, len(values))
                 if values[t-12] == values[t] == "0"), None)


def replay(left, right, backend="auto"):
    data = interleave(left, right)
    row = field(data, stationary=True)
    end = 5434*list(positions(len(data)))[-1]+15
    mode, trace = sample(row, ((t, 2, 1) for t in range(end+5)), backend)
    hit = onset(trace)
    if hit != (end if left == right else None):
        raise AssertionError(hit)
    return mode, hit


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("left")
    p.add_argument("right")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print(replay(args.left, args.right, args.backend))
