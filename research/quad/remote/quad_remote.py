"""Replay an XNOR read from two distant sites in the 272-tick machine.

The ordinary orbit and each diagnostic copy use one continuous packed
Rule 30 light cone. A second packed computation checks the recurrence
of the right half at all gate boundaries.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.quad.station.quad_station import CONTROL, MARK, PERIOD, controller, drive, evolve, from_sample


@lru_cache(None)
def field() -> tuple[int, int]:
    return controller(13)


def write(x: int, i: int, b: int) -> int:
    return x & ~(1 << i) | (b << i)


def input_word(p: int, q: int) -> int:
    return 0x1C7C1310000831AD | (p << 17) | (q << 49)


def replay(p: int, q: int, mode: str, show: bool = False) -> None:
    row, width = field()
    x = input_word(p, q) if mode == "ordinary" else input_word(0, 0)
    row |= x << width
    assert x.bit_length() == 61
    hits = []
    rounds = 2 if mode == "issue" else 13
    for t in range(rounds * PERIOD + 1):
        k, phase = divmod(t, PERIOD)
        if t == 544 and mode == "records":
            for index, b in ((509, p), (237, q)):
                x = write(x, index, b)
                row = write(row, width + index, b)
        if phase == 0:
            assert row >> width == x
            if t == 544:
                assert x >> 509 & 1 == p
                assert x >> 237 & 1 == q
                if show:
                    print(f"tick  544   site 510 = {p}   site 238 = {q}")
            if t == rounds * PERIOD:
                break
            if t >= 816 and t < 3536:
                assert x & 8191 == 4521
        if phase == 35:
            z = drive(x, CONTROL, 35)
            if mode == "issue" and k <= 1:
                b = (p, q)[k]
                row = write(row, width, b)
                z = write(z, 0, b)
            assert row >> width == z
            read = z & 1
            expected = int(p == q) if k == 12 else 0
            if k < 2 and mode != "records":
                expected = (p, q)[k]
            assert read == expected
            x = from_sample(z)
            if show and (k < 2 or k == 12):
                print(f"tick {t:4}   site 1 = {read}")
        if 64 <= phase <= 264 and (phase - 64) % 10 == 0:
            index = width - 21 + (phase - 64) // 10
            assert row >> index & 1 == 1 - read
        probe = row >> (width - 26) & ((1 << 27) - 1)
        if probe == (MARK | 1 << 26):
            assert phase == 35 and read
            hits.append(t)
        row = evolve(row, 1)
        width -= 1
    if mode != "issue":
        wanted = [3299] if p == q else []
        if mode == "ordinary":
            wanted = [35] * p + [307] * q + wanted
        assert hits == wanted
        if show:
            print(f"alarm ticks through 3535   {hits}")


def check() -> None:
    for p, q in product(range(2), repeat=2):
        for mode in ("ordinary", "issue", "records"):
            replay(p, q, mode)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00")
    parser.add_argument("--mode", choices=("ordinary", "issue", "records"), default="ordinary")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if len(args.bits) != 2 or set(args.bits) - set("01"):
        parser.error("use two binary digits")
    if args.check:
        check()
        print("All 12 comparisons passed")
    replay(int(args.bits[0]), int(args.bits[1]), args.mode, show=True)
