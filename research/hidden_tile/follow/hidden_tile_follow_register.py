"""A moving one-cell register driven by a three-input Rule 30 computation."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_bridge import LINK
from research.hidden_tile.follow.hidden_tile_follow_phase import layers, tick
from research.hidden_tile.follow.hidden_tile_follow_station import install as station


@cache
def background():
    return "".join(f"{layers(1)[(3+13*i)%34]:01194b}" for i in range(34))


def install(a, b, c):
    data = f"{LINK:01193b}"[::-1]+station(a, b, c).data
    return Row(data, -1737, left=background())


def position(n):
    return 1909+1776*n, -503-612*n


def _packed(row, probes, changes):
    start = min(x-t for t, x in probes)
    p = int(cone(row, start, 44)[::-1], 2)
    now = 0
    for t, x in probes:
        while now < t:
            if now in changes:
                p ^= 1 << (changes[now]-start-now)
            p = tick(p)
            now += 1
        yield (p >> (x-t-start)) & 1


def replay(a, b, c, count, *, flips=(), backend="auto"):
    """A flip acts on only the sampled cell, just after its sample is recorded."""
    if count < 1 or len(set(flips)) != len(flips) or any(n < 0 or n >= count for n in flips):
        raise ValueError("use a positive count and distinct flip indices in range")
    row = install(a, b, c)
    probes = [(155, 0), (375, 0)]+[position(n) for n in range(count)]
    changes = [position(n) for n in flips]
    if backend == "packed" or (backend == "auto" and not EXE.is_file()):
        name, reads = "packed", list(_packed(row, probes, dict(changes)))
    else:
        name, raw = sample(row, [(t, x, 1) for t, x in probes], backend, flips=changes)
        reads = list(map(int, raw))
    return name, tuple(reads[:2]), tuple(reads[2:])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abc":
        parser.add_argument(key, type=int, choices=(0, 1))
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--flip", type=int, action="append", default=[])
    args = parser.parse_args()
    engine, start, cells = replay(args.a, args.b, args.c, args.count, flips=args.flip)
    print(engine, "diagnostic" if args.flip else "ordinary orbit")
    print(f"site 0 at ticks 155 and 375 reads {start[0]} and {start[1]}")
    for i, bit in enumerate(cells):
        t, x = position(i)
        suffix = "  flip after reading" if i in args.flip else ""
        print(f"return {i:3d}  tick {t:7d}  site {x:7d}  bit {bit}{suffix}")
