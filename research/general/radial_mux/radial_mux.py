"""Replay a chain of NORs and a read from two independent records.

One integer holds the entire required Rule 30 light cone. Each tick
advances the physical origin of the integer by one site. The controller
runs in the row. A second integer checks the exact half-row recurrence.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

BLOCK = 0x1216DD9
MIDDLE = 0xFC4A770
PERIOD = 173


def evolve(x: int, ticks: int) -> int:
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def drive(x: int, pattern: int, ticks: int) -> int:
    for _ in range(ticks):
        x = ((x << 1) | (pattern & 1)) ^ (x | (x >> 1))
        pattern >>= 1
    return x


def inverse(field: list[int], center: int, right: int) -> list[int]:
    old = []
    for bit in field:
        center, right = bit ^ (center | right), center
        old.append(center)
    return old


def command(field: list[int], n: int, pattern: int) -> list[int]:
    for i in reversed(range(n)):
        center = (pattern >> i) & 1
        field = [center] + inverse(field, center, 0)
    return field


@lru_cache(None)
def controller(rounds: int) -> tuple[int, int]:
    field = [1]
    for _ in range(rounds):
        field = command(field, 8, 213)
        for _ in range(15):
            field = command(field[1:], 10, 509)
        for t in reversed(range(14)):
            edge = evolve(BLOCK, t)
            field = inverse(field, edge & 1, edge >> 1 & 1)
        field = [(BLOCK >> i) & 1 for i in reversed(range(28))] + field
        field = command(field, 1, 1)
    n = len(field)
    assert n == 172 * rounds + 1
    return sum(bit << (n - 1 - i) for i, bit in enumerate(field)), n


def follow(answer: int) -> int:
    x = evolve(BLOCK | (answer << 28), 14)
    for _ in range(15):
        x = drive(x, 509, 10) >> 1
    return drive(x, 213, 8)


def word(p: int, q: int, a: int, b: int) -> int:
    return MIDDLE | p | (q << 1) | (a << 31) | (b << 38)


def replay(initial: int, rounds: int, change: bool = False) -> list[tuple[int, int, int]]:
    row, width = controller(rounds)
    row |= initial << width
    x = initial
    records = []
    for k in range(rounds):
        assert row >> width == x
        old, fresh = x & 1, x >> 1 & 1
        answer = drive(x, 1, 1)
        if change and k == 0:
            answer ^= 1
        records.append((old, fresh, answer & 1))
        if k <= 3:
            assert x >> (31 + 172 * k) & 1 == initial >> 31 & 1
            assert x >> (38 + 172 * k) & 1 == initial >> 38 & 1
        for t in range(1, PERIOD + 1):
            row = evolve(row, 1)
            width -= 1
            if t == 1:
                if change and k == 0:
                    row ^= 1 << width
                assert row >> width == answer
            if 17 <= t <= 157 and (t - 17) % 10 == 0:
                index = width - 14 + (t - 17) // 10
                assert (row >> index) & 1 == (answer & 1)
        width += 1
        x = follow(answer)
        assert row >> width == x
        assert x & 1 == answer & 1
        if not old and not (change and k == 0):
            assert x & 1 == 1 - fresh
    return records


def check() -> None:
    for p, q, a, b in product(range(2), repeat=4):
        for change in (False, True):
            if change and not (p == q == 1 or (p == q == 0 and a != b)):
                continue
            z = word(p, q, a, b)
            e = (1 - (p | q)) ^ change
            selected = a if e else b
            r = replay(z, 4, change)
            assert r[0] == (p, q, e)
            assert r[1] == (e, 1 - e, 0)
            assert r[2] == (0, selected, 1 - selected)
            assert r[3][0] == 1 - selected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0010", help="four bits p, q, A, B")
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--change", action="store_true", help="invert only the first computed site")
    parser.add_argument("--check", action="store_true", help="test all proved input cases")
    args = parser.parse_args()
    if len(args.bits) != 4 or set(args.bits) - set("01") or args.rounds < 0:
        parser.error("use four binary digits and a nonnegative round count")
    if args.check:
        check()
        print("16 ordinary and 6 single-site comparisons passed")
    print("round   tick   first site   old   fresh   answer")
    z = word(*map(int, args.bits))
    for k, (o, f, r) in enumerate(replay(z, args.rounds, args.change)):
        print(f"{k:5} {PERIOD*k:6} {k+1:12} {o:5} {f:7} {r:8}")
