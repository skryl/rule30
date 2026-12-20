"""Compute a memory address by AND, then read one of two entries on one Rule 30 orbit."""
import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.buffer.hidden_tile_buffer import MARKER
from research.hidden_tile.follow.hidden_tile_follow import receiver
from research.hidden_tile.overview.hidden_tile import _phase


BASE = 0x23187108C61C578A87108C61C56
MASKS = (1 << 107, 0x15BB << 96, 1 << 92, 0x56EC << 16, 0xE9 << 39)
FIELD = f"{_phase(0, 15):026b}"[::-1]
LINE = ''.join(str(0x18D8D99966363666598D8D99966363666598D8D9996636 >> (2*t) & 3)
               for t in range(91))
TAPS = {"address": (39, 105), "second": (41, 87), "copy": (50, 101), "first": (54, 84)}


def record(request, x, y, first, second):
    """Only literal input switches and common clock tiles are needed."""
    p = BASE
    for value, mask in zip((request, x, y, first, second), MASKS):
        if value not in (0, 1):
            raise ValueError("five binary values required")
        if value:
            p ^= mask
    return f"{p:0109b}"[::-1] + 5 * FIELD


def install(request, x, y, first, second, *, n=180):
    if not isinstance(n, int) or n < 180:
        raise ValueError("receiver parameter must be at least 180")
    upper = record(request, x, y, first, second)
    lower = receiver(n, LINE)
    return Row(lower + upper, 10 * n - 32 - len(lower), "01", FIELD)


@dataclass(frozen=True)
class Result:
    backend: str
    address: int
    copy: int
    entries: tuple[int, int]
    output: int
    reports: tuple[int, ...]


def replay(request, x, y, first, second, *, n=180, flip=None, extra=18, backend="auto"):
    """Flip, if requested, is after the sample on the named tick."""
    row = install(request, x, y, first, second, n=n)
    if flip is not None and (flip not in TAPS or not request):
        raise ValueError("edits are for an active lookup at a named cell")
    if extra < 0:
        raise ValueError("negative replay extension")
    j = 10 * n - 32
    end = 68 * n + 171 + extra
    change = None if flip is None else (TAPS[flip][0], j + TAPS[flip][1])
    checks = [*TAPS.values(), (91, 91)]
    probes = [(t, -194, len(MARKER)) for t in range(end + 1)]
    for t, pos in reversed(checks):
        probes.insert(t, (t, j + pos, 1))
    name, readings = sample(row, probes, backend, flip=change)
    address, b1, copy, b0, output = (int(readings.pop(t)) for t, _ in checks)
    hits = tuple(t for t, bits in enumerate(readings) if bits == MARKER)
    return Result(name, address, copy, (b0, b1), output, hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operands", help="two bits whose AND will be the address")
    parser.add_argument("data", help="two stored bits in address order")
    parser.add_argument("--idle", action="store_true", help="leave the request pin low")
    parser.add_argument("--distance", type=int, default=180, metavar="N")
    parser.add_argument("--flip", choices=TAPS, help="reverse one cell after sampling")
    args = parser.parse_args()
    if any(len(w) != 2 or set(w) - set("01") for w in (args.operands, args.data)):
        parser.error("operands and data must each contain two bits")
    result = replay(int(not args.idle), *map(int, args.operands + args.data),
                    n=args.distance, flip=args.flip)
    print("Address at ticks 39 and 50", result.address, result.copy)
    print("Physical entries in address order", *result.entries)
    print("Raw output at tick 91", result.output)
    print("Detector hits", result.reports, "using", result.backend)


if __name__ == "__main__":
    main()
