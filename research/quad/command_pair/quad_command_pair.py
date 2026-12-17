"""Two physical input bits return to five gates of a cyclic Rule 30 program."""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.quad.command.quad_command import COMMANDS, PERIOD, RECOVER, block, fast, gate, program, signature
from research.quad.station.quad_station import MARK, drive, evolve, from_sample

BASE = 38548446007904456
CODES = ("6767" + "6"*19 + "34444333443336" + "343343343433446" +
         "434433343433346" + "36" + "17")
SCRIPT = tuple(tuple(COMMANDS)[int(i)] for i in CODES)
assert len(SCRIPT) == 71
ROUTES = {22: 36, 36: 51, 51: 66, 66: 68}
READER = signature("erase", 0)
TICKS = len(SCRIPT) * PERIOD


def put(x: int, i: int, value: int) -> int:
    return x ^ (((x >> i & 1) ^ value) << i)


@lru_cache(maxsize=None)
def tile(op: str, nxt: str) -> int:
    """Just enough left cells to see the complete next 272-bit controller block."""
    ctrl, width = program((op, nxt), 1)
    assert width == 544
    assert ctrl >> PERIOD == block(op)
    return ctrl


def compare(sample: int, start: int) -> None:
    """Put each possible bit at the issuing site in a separate copy."""
    stop = ROUTES[start]
    for value in (0, 1):
        x = drive(from_sample(put(sample, 0, value)), RECOVER, 27)
        for op in SCRIPT[start+1:stop]:
            assert op in ("keep", "invert")
            x = fast(op, x)
        assert (x >> 5 & 1) == 1-value
        if not value:
            assert x >> 6 & 1 == 0
            assert drive(x, COMMANDS["imply"][0], 8) & 1 == 1
            assert drive(put(x, 5, 0), COMMANDS["imply"][0], 8) & 1 == 0
        for operand in (0, 1):
            result = drive(put(x, 6, operand), COMMANDS["imply"][0], 8) & 1
            assert result == ((1-value) | operand)


def replay(p: int, q: int, mode: str = "natural", cycles: int = 1,
           show: bool = False, checks: bool = False) -> list[int]:
    a, b = (p, q) if mode == "natural" else (1, 1)
    x = (BASE + a + 2*b) << 6
    assert x.bit_length() == 62
    expected = {
        22: (1, 1-(p & q), 1-(p & q)),
        36: (1-(p & q), 1-p, (1-p) | q),
        51: ((1-p) | q, q, p | q),
        66: (p | q, p, (1-q) | p),
        68: ((1-q) | p, 1-q, 1-(p & q)),
    }
    reports = []
    for epoch in range(cycles):
        previous = 1
        trigger = None
        if show:
            print(f"Cycle {epoch+1}   highest site {x.bit_length()}")
            print(" local tick    op      prior   site 7   answer")
        for i, op in enumerate(SCRIPT):
            if epoch == 0 and i == 4:
                assert x.bit_length() == 1150
                raw = x >> 1080 & 1, x >> 536 & 1
                assert raw == ((1, 1) if mode == "storage" else (p, q))
                if mode == "storage":
                    x = put(put(x, 1080, p), 536, q)
                if show:
                    print(f" tick 1088    sites 1081 and 537   {p} {q}")
            prior, operand = 1-(x >> 5 & 1), x >> 6 & 1
            assert previous == prior and x & 31 == 0
            result = gate(op, prior, operand)
            if epoch == 0:
                if i == 0:
                    assert operand == a
                if i == 2:
                    assert operand == b
                if 4 <= i < 22:
                    assert prior == operand == result == 1
                if i in expected:
                    assert (prior, operand, result) == expected[i]
            issued = result
            if epoch == 0 and mode == "issue" and i in (0, 2):
                issued = p if i == 0 else q
            if i == 68:
                trigger = 1-issued
            if show and i in (0, 2, 22, 36, 51, 66, 68, 69):
                suffix = f"    issue {issued}" if issued != result else ""
                print(f"{PERIOD*i+8:9}     {op:6}  {prior:3}    {operand:4}    "
                      f"{result:4}{suffix}")
            nxt = SCRIPT[(i+1) % len(SCRIPT)]
            row = tile(op, nxt) | (x << 544)
            for k in range(PERIOD):
                width = 544-k
                if k == 8:
                    assert row >> width & 1 == result
                    if checks and i in ROUTES:
                        compare(row >> width, i)
                    if issued != result:
                        row = put(row, width, issued)
                assert (row >> (width-26) & ((1 << 26)-1) == MARK) == (k == 8)
                watch = row >> (width-34) & ((1 << 40)-1) == READER
                assert watch == (i == 69 and k == 0 and trigger == 1)
                if watch:
                    reports.append(TICKS*epoch + PERIOD*i + k)
                row = evolve(row, 1)
            assert row & ((1 << PERIOD)-1) == block(nxt)
            if issued == result:
                assert row >> PERIOD == fast(op, x)
            x = row >> PERIOD
            previous = issued
        assert previous == 1 and x & 63 == 0
        assert x.bit_length() == 62 + TICKS*(epoch+1)
        if epoch == 0:
            assert reports == ([18768] if p and q else [])
    if show:
        print("Detector ticks", reports)
    return reports


def check() -> None:
    for p in (0, 1):
        for q in (0, 1):
            for mode in ("natural", "issue", "storage"):
                replay(p, q, mode, checks=True)
    replay(0, 1, cycles=3, checks=True)
    print("Verified all twelve first cycles, four transfer comparisons per cycle,")
    print("and three ordinary cycles continuing on the same register.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pair", nargs="?", default="11", choices=("00", "01", "10", "11"))
    parser.add_argument("--mode", choices=("natural", "issue", "storage"), default="natural")
    parser.add_argument("--cycles", type=int, default=1)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.cycles < 1:
        parser.error("cycles must be positive")
    if args.check:
        check()
    else:
        replay(int(args.pair[0]), int(args.pair[1]), args.mode, args.cycles, True)
