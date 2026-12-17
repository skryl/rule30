"""Replay a common Rule 30 prefix with five literal slots and a fixed 011 detector."""

from __future__ import annotations

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.bobbin.crossing.bobbin_crossing import ALARM
from research.bobbin.pin.bobbin_pin import walk

WRITE = 278_390_528
READ = 289_400_576
ARRIVAL = 312_738_069
HALF = 1 << 23
PERIOD = 2 * HALF
WIDTH = 59
WINDOWS = tuple(range(ARRIVAL - WIDTH + 1, ARRIVAL + 1))


def initial(a: int, b: int) -> int:
    """Site -arrival + j is bit j of this complete leading prefix."""
    return 433_542_829_279_109_950 ^ (64 * (1 - a)) ^ (184 * (1 - b))


@dataclass(frozen=True)
class Projection:
    launch: int
    returned: int
    windows: tuple[int, ...]

    @property
    def first(self) -> int | None:
        return WINDOWS[self.windows.index(ALARM)] if ALARM in self.windows else None


@cache
def replay(a: int, b: int) -> Projection:
    """Check the entire half-cycle before using the raw XOR recurrence."""
    x = initial(a, b)
    points = (WRITE, READ) + WINDOWS
    times = sorted({t % HALF for t in points} | {HALF})
    records = {}
    last, z = 0, x
    for t in times:
        z = walk(z, t - last)
        records[t] = z
        last = t
    if z != x ^ a:
        raise AssertionError("unexpected half-cycle")

    def at(t: int) -> int:
        return records[t % HALF] ^ ((t // HALF & 1) * a)

    return Projection(at(WRITE) & 1, at(READ) & 1,
                      tuple((at(t) >> (ARRIVAL - t)) & 7 for t in WINDOWS))


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", choices=("00", "01", "10", "11"))
    parser.add_argument("--extra", type=int, default=0, help="extra complete periods before arrival")
    args = parser.parse_args()
    if args.extra < 0:
        parser.error("extra must be nonnegative")
    print("input   slots   write   return   arrival   first 011")
    for u in ([args.input] if args.input else ["00", "01", "10", "11"]):
        a, b = map(int, u)
        q = replay(a, b)
        placed = f"{initial(a, b) >> 3 & 31:05b}"[::-1]
        word = f"{q.windows[-1]:03b}"[::-1]
        first = q.first + PERIOD * args.extra if q.first is not None else "silent through arrival"
        print(f"{u}      {placed}     {q.launch}        {q.returned}        {word}     {first}")
    print("Only on 11 do the write and return dates denote those source commands.")
    print("Lean also proves continued silence on 11.")


if __name__ == "__main__":
    main()
