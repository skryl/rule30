"""Check the 272-tick detector-to-detector transfer in packed rows."""

from __future__ import annotations

import argparse

from research.quad.parity.quad_parity import PERIOD, advance, prefix
from research.quad.station.quad_station import MARK, evolve


def bit(a: int, index: int) -> int:
    return (a >> index) & 1


def put(a: int, index: int, value: int) -> int:
    return (a & ~(1 << index)) | (value << index)


def observed(row: int, width: int) -> int:
    assert row >> (width - 26) & ((1 << 26) - 1) == MARK
    return bit(row, width)


def check(word: int, rounds: int, show: bool = False) -> tuple[int, int]:
    low, width = prefix(rounds + 1, False)
    row = evolve(low | (word << (width + 1)), 1)
    width -= 1
    other = row ^ (1 << width)
    guards = links = 0
    if show:
        print("visit    read    controls    next    comparison    restored")
    for n in range(rounds):
        old = observed(row, width)
        assert old == 1 - (word & 1)
        assert observed(other, width) == 1 - old
        index = width - 240
        x = evolve(row, 240)
        y = evolve(x, 1)
        assert (bit(x, index + 2), bit(y, index - 1)) == (1 - old, old)
        changed = evolve(row ^ (1 << width), 240)
        assert bit(changed, index + 2) == old
        assert bit(evolve(changed, 1), index - 1) == 1 - old

        row = evolve(y, 31)
        width -= PERIOD
        word = advance(word)
        current = observed(row, width)
        assert current == 1 - (word & 1)
        if not old:
            for p in (0, 1):
                a = evolve(put(x, index + 2, p), 1)
                assert bit(a, index - 1) == old
                for q in (0, 1):
                    z = evolve(put(a, index - 1, q), 31)
                    assert observed(z, width) == ((1-q) & ((1-p) | current))
        if current:
            assert observed(evolve(y ^ (1 << (index - 1)), 31), width) == 0
            link = "site 1"
        elif not old:
            assert observed(evolve(x ^ (1 << (index + 2)), 32), width) == 1
            link = "site 3"
        else:
            link = "open"
        links += link != "open"

        if current:
            alt = evolve(other, 241)
            mask = ((1 << 12) - 1) << index
            restored = (alt ^ y) & mask
            other = evolve(alt ^ restored, 31)
        else:
            alt = evolve(other, 240)
            mask = 4 if old else 0x1fffa
            restored = (alt ^ x) & (mask << index)
            other = evolve(alt ^ restored, 32)
        assert observed(other, width) == 1 - current
        assert (other ^ row).bit_length() == width + PERIOD * (n + 1) + 1
        guards = max(guards, restored.bit_count())
        if show:
            print(f"{n:5} {old:7}       {1-old} {old}      {current}       "
                  f"{link:6}       {restored.bit_count():3}")
    return links, guards


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--word", type=lambda x: int(x, 0), default=1)
    parser.add_argument("--rounds", type=int, default=10)
    args = parser.parse_args()
    if args.word < 0 or args.rounds < 0:
        parser.error("word and rounds must be nonnegative")
    if args.check:
        results = [check(a, 12) for a in range(64)]
        assert all(x >= 6 and k <= 15 for x, k in results)
        print("Verified 768 transitions across all 64 six-bit inputs.")
    else:
        count, maximum = check(args.word, args.rounds, True)
        print(f"{count} links, at most {maximum} restored sites in the separate comparison.")
