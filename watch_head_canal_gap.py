"""One physical reading window with a suffix-independent shutdown."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from orbits import sample
from rule30 import Row, binary
from watch_head_canal import SAFE, WALL

SHUT = "1"*30+"0100010"


def verify():
    """Independently allow a fresh bit above the eleven stored sites every tick."""
    states = set(range(2048))
    for c in map(int, SHUT):
        if not c and any(x & 1 for x in states):
            raise AssertionError("false report during shutdown")
        states = {(((x << 1) | c) ^ (x | (x >> 1))) & 2047
                  for z in states for x in (z, z+2048)}
    if not states <= SAFE:
        raise AssertionError("missed the permanent lock")
    return states


def rewind(commands, terminal, width):
    """Bit-parallel temporal columns, from site zero to the west.

    Low bits are early. The top bit in each column comes from the
    required last row. Commands prescribe site zero only until a hit.
    """
    ticks = len(commands)
    high = 1 << ticks
    mask = high-1
    a, b = int(commands[::-1] or "0", 2), 0
    cells = bytearray(width)
    for j in range(width):
        if terminal[j % len(terminal)] == "1":
            a |= high
        cells[width-j-1] = 48+(a & 1)
        a, b = ((a >> 1) ^ (a | b)) & mask, a
    return cells.decode("ascii")


@lru_cache(maxsize=8)
def west(limit):
    if limit < 0:
        raise ValueError("negative limit")
    program = "0"*limit+SHUT
    return rewind(program, WALL, 41*len(program))


def install(limit, bits):
    prefix = west(limit)
    return Row(prefix+binary(bits), 1-len(prefix), WALL)


@dataclass(frozen=True)
class Result:
    engine: str
    first: int | None
    lock: int | None
    through: int


def replay(limit, bits, *, backend="auto"):
    x = install(limit, bits)
    k = limit+len(SHUT)
    end = max(k, len(bits))+104
    windows = [(t, 0, 2) for t in range(end+1)]
    windows.append((k, 1, 11))
    windows.sort()
    name, reads = sample(x, windows, backend)
    first = next((t for (t, j, _), value in zip(windows, reads, strict=True)
                  if j == 0 and value == "01"), None)
    expected = bits[:limit].find("1")
    if first != (None if expected < 0 else expected):
        raise AssertionError((limit, bits, first, expected))
    lock = None
    if first is None:
        lock = int(reads[k+1][::-1], 2)
        if lock not in SAFE:
            raise AssertionError(("unprotected", k, lock))
    return Result(name, first, lock, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("bits")
    args = parser.parse_args()
    verify()
    print(replay(args.limit, args.bits))
