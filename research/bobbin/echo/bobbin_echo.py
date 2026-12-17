"""Exact 59-cell projections of the three-high experiment and six one-cell tests."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache

from research.bobbin.crossing.bobbin_crossing import ALARM, FIRST, PERIOD
from research.bobbin.pin.bobbin_pin import launch, walk

BAND = 433_542_797_550_762_289
DELAY = 34_833
T = FIRST + PERIOD * DELAY
FULL = 1 << 24
DATES = (131_328, 4_719_360, 4_722_432, 9_692_928, 278_390_528, 289_400_576)
COMMANDS = (1, 2, 3, 10, 11, 14)
OFFSETS = (2, 8, 0, 0, 3, 0)
LAGS = (0, 13, 0, 13, 21, 21)
RANKS = (4, 11, 4, 11, 15, 15)
POWERS = (19, 23, 22, 24, 24, 24)
WINDOWS = tuple(range(T - 37, T + 22))


@dataclass(frozen=True)
class Run:
    snapshots: tuple[int, ...]
    windows: tuple[int, ...]

    @property
    def bits(self) -> tuple[int, ...]:
        return tuple((x >> (21 - d)) & 1 for x, d in zip(self.snapshots, LAGS))

    @property
    def first(self) -> int | None:
        if ALARM not in self.windows:
            return None
        return WINDOWS[self.windows.index(ALARM)]


def projected(x: int, start: int, power: int, dates: tuple[int, ...]) -> tuple[int, ...]:
    """Use a period only after checking the entire projected word returns."""
    period = 1 << power
    offsets = tuple((t - start) % period for t in dates)
    last = 0
    values = {0: x}
    current = x
    for end in sorted(set(offsets) | {period}):
        current = walk(current, end - last)
        values[end] = current
        last = end
    if current != x:
        raise AssertionError("cycle failed")
    return tuple(values[j] for j in offsets)


def words(xs: tuple[int, ...]) -> tuple[int, ...]:
    return tuple((x >> (21 + T - t)) & 7 for x, t in zip(xs, WINDOWS))


@cache
def normal() -> Run:
    data = projected(BAND, T, 24, DATES + WINDOWS)
    return Run(data[:6], words(data[6:]))


@cache
def trial(j: int) -> Run:
    """One run with a single diagnostic flip at event j, numbered from zero."""
    if j not in range(6):
        raise ValueError("event must be between 0 and 5")
    before = normal().snapshots
    mask = 1 << (21 - LAGS[j])
    if j >= 4:
        # The lowest projected bit is left-permutive for every subsequent step.
        return Run(before[:j] + tuple(q ^ mask for q in before[j:]),
                   tuple(w ^ int(t == T + 21) for w, t in zip(normal().windows, WINDOWS)))
    data = projected(before[j] ^ mask, DATES[j], POWERS[j], DATES[j:] + WINDOWS)
    return Run(before[:j] + data[:6 - j], words(data[6 - j:]))


def check_queue() -> None:
    for i, t, k, rank in zip(COMMANDS, DATES, OFFSETS, RANKS):
        tick, q = launch(1, 1, i)
        if tick != t or q.bits[k] != "1" or rank != i + 1 + k:
            raise AssertionError("source event mismatch")


def main() -> None:
    check_queue()
    u = normal()
    print("Actual values       ", *u.bits)
    print("Changed later values             First 011")
    for j in range(6):
        v = trial(j)
        marks = ["." if i <= j else str(x ^ y) for i, (x, y) in enumerate(zip(u.bits, v.bits))]
        print(f"Flip event {j + 1}        ", *marks, f"    {v.first}")


if __name__ == "__main__":
    main()
