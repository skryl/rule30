"""Read one of two hidden Rule 30 bits using a stored address and one request pin."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.buffer.hidden_tile_buffer import DRIVE, MARKER, _inverse, _stripe
from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.turn.hidden_tile_turn import _under, packet


# Bit zero is the guard, followed by 80 cells of storage.
BASE = 0x0E529FA394A1B593686D6
MASKS = (1 << 76, 3 << 79, 0x19 << 44, 0x6F << 10)
TONE = ''.join(str(0x6CD8D8D99B36363666CD8D8D99B3636 >> (2 * t) & 3) for t in range(62))
CONTACTS = {"address": (1, 81), "first": (10, 58), "second": (36, 52)}


def record(request, address, first, second):
    """The 81-cell record and its three common background tiles."""
    p = BASE
    for value, mask in zip((request, address, first, second), MASKS):
        if value not in (0, 1):
            raise ValueError("four binary values required")
        if value:
            p ^= mask
    return f"{p:081b}"[::-1] + 3 * WORDS[0]


@lru_cache(maxsize=3)
def receiver(n, tone=TONE):
    """One fixed western half-row for the given distance, independent of all four bits."""
    if not isinstance(n, int) or n < 149:
        raise ValueError("receiver parameter must be at least 149")
    target = _stripe(-198, -194) + MARKER[:-1]
    tape = _inverse(target, 1, "00") + "001"
    cold = (WORDS[0] * (3 * n + 1))[-(78 * n + 1):]
    terminal = _inverse(tape, 68 * n + 10, DRIVE) + cold
    dock = _under(terminal, 69) + packet("I")
    return _inverse(dock, len(tone), tone)


def install(request, address, first, second, *, n=149):
    upper = record(request, address, first, second)
    lower = receiver(n)
    return Row(lower + upper, 10 * n - 3 - len(lower), "01", WORDS[0])


@dataclass(frozen=True)
class Result:
    backend: str
    address: int
    entries: tuple[int, int]
    output: int
    reports: tuple[int, ...]


def replay(request, address, first, second, *, n=149, flip=None, extra=18, backend="auto"):
    """Read each physical cell and the fixed detector. Optional edits are diagnostic."""
    row = install(request, address, first, second, n=n)
    if flip is not None and flip not in CONTACTS:
        raise ValueError("unknown intervention")
    if extra < 0:
        raise ValueError("negative replay extension")
    j = 10 * n - 3
    end = 68 * n + 142 + extra
    change = None if flip is None else (CONTACTS[flip][0], j + CONTACTS[flip][1])
    checks = [(t, j + i, 1) for t, i in (*CONTACTS.values(), (62, 62))]
    probes = [(t, -194, len(MARKER)) for t in range(end + 1)]
    for t, site, width in reversed(checks):
        probes.insert(t, (t, site, width))
    name, readings = sample(row, probes, backend, flip=change)
    a, b, c, output = (int(readings.pop(t)) for t, _, _ in checks)
    hits = tuple(t for t, bits in enumerate(readings) if bits == MARKER)
    return Result(name, a, (1 - b, 1 - c), output, hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int, choices=(0, 1))
    parser.add_argument("data", help="two stored bits in order")
    parser.add_argument("--idle", action="store_true", help="leave request pin low")
    parser.add_argument("--distance", type=int, default=149, metavar="N")
    parser.add_argument("--flip", choices=CONTACTS, help="change one reached cell after sampling")
    args = parser.parse_args()
    if len(args.data) != 2 or set(args.data) - set('01'):
        parser.error("data must contain two bits")
    result = replay(int(not args.idle), args.address, *map(int, args.data),
                    n=args.distance, flip=args.flip)
    print("Recovered address", result.address, "and data", *result.entries)
    print("Raw output at tick 62", result.output)
    print("Detector hits", result.reports, "using", result.backend)


if __name__ == "__main__":
    main()
