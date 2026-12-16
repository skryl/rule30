"""Exhaust finite right-moving strips under blank and period-17 exteriors."""
from collections import Counter
import argparse


def tile():
    """First two rays of the repeating 26-cell clock from HiddenTile."""
    start = x = 0x2CA53F4
    drive = []
    for _ in range(17):
        drive.append(x & 3)
        u = x | x << 26
        x = (u ^ (u >> 1 | u >> 2)) & ((1 << 26)-1)
    if x != start:
        raise AssertionError("period mismatch")
    return tuple(drive)


def traces(width, drive):
    """Compute rightmost changes after P, 2P, 4P, ... by squaring the map."""
    if width <= 0 or not drive or any(x not in range(4) for x in drive):
        raise ValueError("positive width and a nonempty drive of two-bit words required")
    size = 1 << width
    image = list(range(size))
    for v in drive:
        u = v << width
        image = [(x ^ ((x | u) >> 1 | (x | u) >> 2)) & (size-1) for x in image]
    paths = [[] for _ in range(size)]
    for _ in range(width+1):
        if all(x == y for x, y in enumerate(image)):
            return paths
        for x, y in enumerate(image):
            if x != y:
                paths[x].append((x ^ y).bit_length()-1)
        image = [image[y] for y in image]
    raise AssertionError("the strip did not return")


def check(taps, period):
    gaps = [a-b for a, b in zip(taps, taps[1:])]
    hits = Counter()
    for j, gap in enumerate(gaps):
        if gap <= 0:
            raise AssertionError(("non-decreasing", taps))
        for m in range(1, min(1 << j, len(gaps)-j)+1):
            if taps[j]-taps[j+m] < 2*m-1:
                raise AssertionError(("density", taps, j, m))
        if gap != 1:
            continue
        q = (period & -period) << j
        m = 0
        for x in gaps[j+1:]:
            if m >= q or (x == 1) != (m+1 == q):
                raise AssertionError(("successor", taps, j, m, q))
            if x != 2:
                hits[q, x == 1] += 1
                break
            m += 1
        if m >= q:
            raise AssertionError(("overlong", taps, j, m, q))
    return hits


def survey(width, drive):
    paths = traces(width, drive)
    counts = Counter()
    for taps in paths:
        counts.update(check(taps, len(drive)))
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=14)
    args = parser.parse_args()
    for clock in ((0,), (0, 0), tile(), tile()*2):
        print("period", len(clock), dict(sorted(survey(args.width, clock).items())))
