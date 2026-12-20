"""One generated Rule 30 bit controls its own travel speed on a periodic rail."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_path import WORDS, plate
from research.hidden_tile.follow.hidden_tile_follow_register import install as register
from research.hidden_tile.follow.hidden_tile_follow_unary import fields


@cache
def rail():
    parts = []
    for n in range(34):
        p = (16+45*n) % 34
        parts.extend((plate(1, p)[::-1], f"{fields('N')[(p+13)%34]:03789b}",
                      plate(1, (p+32)%34)[::-1]))
    return "".join(parts)


def install(a, b, c):
    head = register(a, b, c)
    return Row(plate(1, 3)+head.data, -2931, left=rail())


def replay(a, b, c, count, *, flips=(), backend="auto"):
    if count <= 0 or len(flips) != len(set(flips)) or any(i < 0 or i >= count for i in flips):
        raise ValueError("use a positive count and distinct flip indices in range")
    x = install(a, b, c)
    engine, (bit,) = sample(x, [(1909, -503, 1)], backend)
    d = int(bit)
    t, j = 1909, -503
    expected, changes, windows = [], [], []
    for n in range(count):
        windows.append((t, j, 17))
        expected.append(WORDS[d])
        if n in flips:
            changes.append((t, j))
            d ^= 1
        t += 4647-34*d
        j -= 1530+34*d
    engine, words = sample(x, windows, engine, flips=changes)
    if words != expected:
        raise AssertionError("unexpected register contents")
    return engine, [(t, i, int(w[0])) for (t, i, _), w in zip(windows, words)]


def watch(a, b, c, n, *, backend="auto"):
    """Compare both branches at the same physical site without computing the bit."""
    if n < 0:
        raise ValueError("negative station number")
    if backend == "auto" and not EXE.is_file() and n:
        raise RuntimeError("build orbit_fast for long runs")
    x = install(a, b, c)
    j = -503-70380*n
    end = 1909+213762*n
    hits = []
    for d, word in enumerate(WORDS):
        engine, t = first(x, word, end, backend, site=j)
        if t is not None:
            hits.append((t, d))
            end = t
    return engine, j, min(hits) if hits else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", help="three bits")
    parser.add_argument("count", type=int)
    parser.add_argument("--flip", type=int, action="append", default=[])
    parser.add_argument("--watch", type=int, help="also check stationary marker on the unedited run")
    args = parser.parse_args()
    bits = tuple(map(int, args.inputs))
    print(replay(*bits, args.count, flips=args.flip))
    if args.watch is not None:
        print(watch(*bits, args.watch))
