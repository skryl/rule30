"""Physical replay of the variable-speed Rule 30 scan.

Site j+t is bit j-bottom of the moving row at tick t.  Nothing in the
encoder depends on a selected address or on the eventual number of highs.
"""

from dataclasses import dataclass
from functools import lru_cache
from typing import Sequence

Record = tuple[bool, bool]
BASE = 0x252594B6594B652D9652594B6594965259496525949652D94B6594B652D9652D94B65
DELAY = 0x252594B652D96525949652D94B6594B6594B65949652D94B65
MERGE = 0x949652594B6594B6594B652D94B65
CUE = 0x94B652D94B65
PULSE = 0xBC


def step(row: int) -> int:
    """One ordinary tick in coordinates moving east by one site."""
    return row ^ ((row >> 1) | (row >> 2))


def edge(t: int) -> int:
    return (0x6C3996 >> (2 * ((t + 11) % 12))) & 3


def _pull_byte(x: int) -> int:
    """Invert eight cells, proceeding west with two eastern bits of context."""
    q = x >> 8
    result = 0
    for i in reversed(range(8)):
        bit = ((x >> i) & 1) ^ bool(q)
        result |= bit << i
        q = ((q & 1) << 1) | bit
    return result | (q << 8)


_PULL = tuple(map(_pull_byte, range(1024)))


@lru_cache(maxsize=8)
def wind(ticks: int) -> int:
    """Initial 5*ticks cells forming the western cap.

    The goal at tick T is an alternating half-line with the easternmost
    cell high. The initial row extends that alternation to the west
    beyond the returned bits. Only the fixed twelve-phase clock is used.
    """
    width = 5 * ticks
    length = (width + 7) // 8
    data = bytearray([0xAA]) * length
    table = _PULL
    for t in reversed(range(ticks)):
        q = edge(t) << 8
        for i, value in enumerate(data):
            pair = table[q | value]
            data[i] = pair & 255
            q = pair & 768
    return int.from_bytes(data, "big") >> (8 * length - width)


@dataclass(frozen=True)
class Layout:
    # The cap occupies rays strictly below bottom. A blank east end is implicit.
    bottom: int
    top: int
    packed: int

    @property
    def cap_time(self) -> int:
        return 1 - self.bottom

    def full(self) -> tuple[int, int]:
        """Leftmost site and finite patch, west to east in increasing bit order."""
        ticks = self.cap_time
        return self.bottom - 5 * ticks, (self.packed << (5 * ticks)) | wind(ticks)


def encode(address: bool, records: Sequence[Record], threshold: int) -> Layout:
    """Place literal bits, timing tiles and the fixed finish line."""
    n = len(records)
    if not 0 <= threshold <= n:
        raise ValueError("threshold must be between zero and the record count")
    start = 13 + 60 * threshold
    lanes = 76 * n + 10
    row = 0x224890E5 | (int(address) << 20)
    for left, right in records:
        row = (row << 274) | BASE | (int(left) << 195) | (int(right) << 263)
        for _ in range(5):
            row = (row << 198) | DELAY
    row = (row << 116) | MERGE
    for _ in range(lanes):
        row = (row << 48) | CUE
    return Layout(start - 48 * lanes, start + 1264 * n + 116, row)


def score(address: bool, records: Sequence[Record]) -> int:
    """Independent prediction, never used by the encoder or raw monitor."""
    total = 0
    for record in records:
        address = record[int(address)]
        total += int(address)
    return total


def first(layout: Layout, *, full: bool = False) -> int | None:
    """Check all stationary windows through the protected interval.

    Before cap_time the cone of sites 0..9 lies entirely in the scan strip.
    Full mode includes the western preimage and checks the alternating stop
    in the no-hit case. Lean proves the stop remains dark indefinitely.
    """
    t_end = layout.cap_time
    lo, row = layout.full() if full else (layout.bottom, layout.packed)
    for t in range(t_end):
        if (row >> (-lo - t)) & 1023 == PULSE:
            return t
        row = step(row)
    if full:
        width = 5 * t_end
        mask = (1 << width) - 1
        if (row & mask) != 2 * mask // 3:
            raise AssertionError("the western cap failed to reach its alternating stop")
    return None
