"""Two physical inputs approaching a common AND on a Rule 30 row."""
import argparse
from dataclasses import dataclass

from research.double_relay_bobbin_track.post_glint.double_relay_bobbin_track_post_glint import MASK, QUIET, background
from research.general.rule30.rule30 import Row


def point(t, extra=0):
    if t < 4 or t % 2 or extra < 0:
        raise ValueError("use an even collision time >= 4 and a nonnegative extra distance")
    return 28 * (t + 1 + extra)


def stock(t, p):
    """The shared preparation. No operands enter this calculation."""
    if t < 4 or t % 2 or p % 28 or p <= 21 * t + 9:
        raise ValueError("invalid time or placement")
    start = p - 21 * t
    west = [background(i) for i in range(start, p)]
    for r in range(1, t + 1):
        right, farther = (t - r) % 2, 1
        for j in range(len(west) - 1, 0, -1):
            west[j] ^= right | farther
            right, farther = west[j], right
        west = west[1:]
    return "".join(map(str, west))


def seed(t, p, a, b):
    """Place inputs at p+t and p-t+2, with no switches in the stock."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("operands must be bits")
    start = p - 21 * t
    left = "".join(str(background(start - 1 - i, -t)) for i in range(28))
    east = 2 + 4 * b + (a << (2 * t))
    suffix = "".join(str((east >> i) & 1) for i in range(2 * t + 1))
    return Row(stock(t, p) + suffix, start, left, "0")


@dataclass(frozen=True)
class Replay:
    paths: tuple
    crossing: tuple
    generated: int
    reports: tuple


def replay(row, t, p, ticks, flip=False):
    """Read both paths, the collision, and the stationary sensor every tick.

    The optional edit changes only the computed cell after recording it.
    """
    if ticks < t + p + 6:
        raise ValueError("the replay must include both potential arrivals and paths")
    x = sum(row[i] << (i + ticks) for i in range(-ticks, ticks + 10))
    reports = []
    paths = []
    for i in range(ticks + 1):
        pad = ticks - i
        if i <= t - 2:
            paths.append(((x >> (pad + p + t - i)) & 1, (x >> (pad + p - t + 2 + i)) & 1))
        if i == t - 1:
            crossing = tuple((x >> (pad + j)) & 1 for j in range(p - 1, p + 2))
        if i == t:
            generated = (x >> (pad + p)) & 1
            if flip:
                x ^= 1 << (pad + p)
        if (x >> pad) & MASK not in QUIET:
            reports.append(i)
        x ^= (x >> 1) | (x >> 2)
    return Replay(tuple(paths), crossing, generated, tuple(reports))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time", type=int, nargs="?", default=8)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    t = args.time
    p = point(t, args.extra)
    print("input sites", p + t, p - t + 2)
    print("collision time and site", t, p)
    for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
        history = replay(seed(t, p, a, b), t, p, 2 * (p + t) + 100, args.flip)
        print(a, b, "crossing", history.crossing, "generated", history.generated,
              "first", history.reports[0], "reports", len(history.reports))


if __name__ == "__main__":
    main()
