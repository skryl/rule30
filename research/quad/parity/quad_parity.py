"""Compare one continuous packed Rule 30 row with two parity recurrences.

The ordinary clock reads site 2 and continues through every report.
With --tap the clock instead reads site 15 and stops at the first report.
The initial row is the only input. All integers are low site first.
"""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.quad.station.quad_station import MARK, PERIOD, carrier, controller, evolve

P = 0x092AEA0B58847E128F84D12AA0B42AE1554DBB53AACD34F046C67E80A91455492F57
Q = 0x7B27AE4FB597441B536AF95BAB82AC780A8C689992D39D37852F5A54757368E5DB60
MASK = (1 << PERIOD) - 1
DETECTOR = MARK | (1 << 26)


def advance(a: int, tap: bool = False) -> int:
    return evolve((P if tap else Q) | (a << PERIOD), PERIOD)


def forward(a: int) -> int:
    return evolve((P >> 241) | (a << 31), 18)


def back(a: int) -> int:
    return evolve((Q >> 31) | (a << 241), 254)


@lru_cache(maxsize=8)
def prefix(rounds: int, tap: bool) -> tuple[int, int]:
    """Keep the fixed prefix at the selected phase, leaving the word free."""
    row, width = controller(rounds + 1)
    offset, cells = (16, 14) if tap else (34, 1)
    row = evolve(row | (4521 << width), offset)
    width -= offset
    return row & ((1 << (width + cells)) - 1), width


def compare(history: dict[int, tuple[int, int]], row: int, width: int,
            prior: int, odd: int) -> None:
    """Test independent, one-site counterfactuals at one ordinary read."""
    def response(delay: int, site: int, value: int | None = None) -> bool:
        original, before = history[delay]
        assert before - width == delay and evolve(original, delay) == row
        index = before + site - 1
        if value is not None and (original >> index) & 1 != value:
            return False
        alternative = evolve(original ^ (1 << index), delay)
        difference = alternative ^ row
        assert difference.bit_length() == index + 1
        if difference & ((1 << (width + 1)) - 1) != 1 << width:
            return False
        assert (alternative >> (width - 26)) & ((1 << 27) - 1) == MARK | (odd << 26)
        returned = evolve(alternative, 237)
        assert carrier(returned >> (width - 237), 1 - odd)
        assert (returned ^ evolve(row, 237)).bit_length() == index + 1
        return True

    def linked(gap: int, delay: int) -> bool:
        x, before = history[gap + delay]
        first = before + 7
        second = first - gap
        original = (x >> first) & 1
        for p in (0, 1):
            start = x ^ ((p ^ original) << first)
            y = evolve(start, gap)
            if y >> second & 1 != original ^ p:
                return False
            for q in (0, 1):
                z = evolve((y & ~(1 << second)) | (q << second), delay)
                if (z ^ row) & ((1 << (width + 1)) - 1) != q << width:
                    return False
                if p != original:
                    assert (z ^ row).bit_length() == first + 1
                assert carrier(evolve(z, 237) >> (width - 237), odd ^ q)
        return True

    assert any(response(*pair) for pair in ((15, 7), (10, 5), (3, 4)))
    if prior:
        assert response(19, 15, odd)
        assert response(7, 8)
    if not odd:
        assert linked(1, 11) or linked(2, 11)
        assert response(11, 8, 0)
        assert any(response(delay, 8, 1) for delay in (12, 8, 7))
    elif prior:
        assert linked(2, 7)
        assert response(7, 8, 0) and response(9, 8, 1)


def replay(a: int, rounds: int, tap: bool = False, show: bool = False) -> list[int]:
    row, width = prefix(rounds, tap)
    cells, block, read, start = (14, P, 19, 48) if tap else (1, Q, 1, 30)
    row |= a << (width + cells)
    reports = []
    history = {}
    if show:
        print(" visit    tick     bits     word low 32    report")
    prior = None
    for k in range(rounds):
        assert row >> (width + cells) == a
        assert row >> (width + cells - PERIOD) & MASK == block
        odd = a & 1
        if prior == 1:
            assert (row >> (width + 1)) & 15 == (7 if odd else 10)
        if show:
            print(f"{k:6} {k * PERIOD + read:7} {a.bit_length():8} "
                  f"     {a & 0xffffffff:08x}       {1 - odd}")
        if not odd:
            reports.append(k * PERIOD + read)
        expected = advance(a, tap)
        for t in range(PERIOD):
            alarm = row >> (width - 26) & ((1 << 27) - 1)
            assert (alarm == DETECTOR) == (t == read and not odd)
            if t == read:
                assert row >> width & 1 == 1 - odd
                if prior is not None:
                    compare(history, row, width, prior, odd)
            if not tap and PERIOD + 1 - t in (3, 7, 8, 9, 10, 11, 12, 13, 15, 19):
                history[PERIOD + 1 - t] = row, width
            if start <= t <= start + 200 and (t - start) % 10 == 0:
                index = width - 21 + (t - start) // 10
                assert row >> index & 1 == odd
            if t == start + 208:
                assert carrier(row >> width, odd)
            if tap and t == 18:
                assert row >> (width + 1) == forward(a)
                assert row >> (width + 1) & 15 == (7 if odd else 10)
            if not tap and odd and t == 254:
                assert row >> (width + 14) == back(a)
                assert row >> (width + 14 - PERIOD) & MASK == P
                assert forward(back(a)) == expected
            row = evolve(row, 1)
            width -= 1
        assert row >> (width + cells) == expected
        if a:
            assert expected.bit_length() == a.bit_length() + PERIOD
        if tap and not odd:
            break
        prior = odd if not tap else None
        a = expected
    return reports


def check() -> None:
    for a in range(512):
        z = forward(a)
        assert z & 15 == (7 if a & 1 else 10)
        if a & 1:
            assert advance(z) == forward(advance(a, True))
            assert back(z) == advance(a, True)
            assert forward(back(a)) == advance(a)
    for a, first in ((0, 0), (1, 7), (7, 15), (9, 19), (17, 1)):
        t = replay(a, 20, True)
        p = replay(forward(a), 20)
        assert t == [first * PERIOD + 19] and p[0] + 18 == t[0]
    assert replay(0, 20) == [1, 2449]
    assert replay(1, 20) == [1633]
    assert replay(2, 20) == [1, 273, 4081]
    print("Verified 512 clock shifts, 13 packed runs, site toggles and transfers.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=lambda s: int(s, 0), default=1)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--tap", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.word < 0 or args.rounds < 0:
        parser.error("word and rounds must be nonnegative")
    if args.check:
        check()
    else:
        print("Report ticks", replay(args.word, args.rounds, args.tap, True))
