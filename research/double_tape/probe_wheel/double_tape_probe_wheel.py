#!/usr/bin/env python3
"""A retained three-bit arithmetic register beside an unbounded countdown."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay.guard.double_relay_guard import _bits
from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_distance.double_tape_probe_distance import STEP, _reading, _windows_at, countdown
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


def code(amount, plus):
    _natural(amount)
    if amount >= 8 or plus not in (0, 1):
        raise ValueError("expected a three-bit amount and an arithmetic polarity")
    low = amount & 1
    return 240+8*low+4*(amount >> 1 & 1)+2*(low ^ int(plus))+(amount >> 2)


def install(n, amount, plus=False, *, left="0", tail=None):
    prefix = _bits(code(amount, plus), 8)
    x = countdown(0, n, tail=tail)
    return Row(prefix+x.data, -10, left, x.right)


@dataclass(frozen=True)
class Visit:
    tick: int
    amount: int
    plus: bool
    zero: bool
    low: int
    intermediate: int
    wire: int


def _digit(raw):
    return (raw >> 3 & 1)+2*(raw >> 2 & 1)


def observe(row, n, backend="auto", *, edits=()):
    """Sample the exact orbit. Optional (visit, ray) edits follow the early write."""
    _natural(n)
    masks, changes, windows = {}, [], []
    for i, j in edits:
        _natural(i)
        if i >= n or j not in range(-10, -6):
            raise ValueError("choose a positive visit and a ray from -10 through -7")
        masks[i] = masks.get(i, 0) ^ (1 << (j+10))
        changes.append((STEP*i+16, STEP*i+16+j))
    for i in range(n+1):
        t = STEP*i
        windows.append((t, t-10, 8))
        windows.extend(_windows_at(i, 0))
        windows.extend(((t+16, t+6, 4), (t+17, t+8, 1)))
    words = iter(sample(row, windows, backend, flips=changes)[1])
    expected = None
    visits = []
    for i in range(n+1):
        start = packed(next(words))
        d = _digit(start)
        high = start & 1
        amount = d+4*high
        plus = (start >> 1 ^ d) & 1
        if code(amount, plus) != start or (expected is not None and expected != start):
            raise AssertionError(f"wrong opening register at visit {i}")
        if _reading(words) != (0, int(i < n), int(i == n)):
            raise AssertionError("incorrect geometric marker or live zero sample")
        raw = packed(next(words))
        low = _digit(raw)
        if (low != (d-(i < n)) % 4 or (raw & 1) != (high ^ (d < 2))
                or (raw >> 1 & 1) != 1-plus):
            raise AssertionError("wrong physical write at tick 16")
        intermediate = raw ^ masks.get(i, 0)
        u = _digit(intermediate)
        polarity = 1-(intermediate >> 1 & 1)
        wire = int(next(words))
        if wire != ((u == 0) ^ polarity):
            raise AssertionError("wrong one-cell zero test")
        expected = code(u+4*((intermediate & 1) ^ wire), polarity)
        if i < n and i not in masks and expected != code((amount+(3 if plus else -1)) % 8, plus):
            raise AssertionError("incorrect arithmetic return")
        visits.append(Visit(STEP*i, amount, bool(plus), i == n, low, intermediate, wire))
    return tuple(visits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("amount", type=int, choices=range(8))
    parser.add_argument("--plus", action="store_true")
    parser.add_argument("--flip", action="append", nargs=2, type=int,
                        metavar=("VISIT", "RAY"), default=[])
    args = parser.parse_args()
    row = install(args.count, args.amount, args.plus)
    for visit in observe(row, args.count, edits=args.flip):
        print(visit)


if __name__ == "__main__":
    main()
