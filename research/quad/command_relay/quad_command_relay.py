"""A single distant bit changes four successive Rule 30 gate returns."""

from __future__ import annotations

import argparse

from research.quad.command.quad_command import COMMANDS, PERIOD, block, fast, gate
from research.quad.command_pair.quad_command_pair import BASE, READER, put, tile
from research.quad.station.quad_station import MARK, drive, evolve

# Each row gives the source instruction, record delay, polarity,
# reload instruction, receiving instruction and local test input.
LINKS = (
    (22, 6, 1, 58, 74, "11"),
    (74, 8, 1, 124, 139, "10"),
    (139, 9, 0, 189, 211, "11"),
    (211, 11, 0, 276, 287, "01"),
)
CODES = ("6767" + "6"*18 +
         "67" + "3"*26 + "43444333" + "6" + "444443333433333" +
         "67" + "3"*37 + "43443444333" + "6" + "43444343344433" +
         "67" + "3"*41 + "4344343" + "6" + "333434433343334433333" +
         "67" + "3"*54 + "434443434" + "6" + "4433443333" +
         "617")
SCRIPT = tuple(tuple(COMMANDS)[int(i)] for i in CODES)
assert len(SCRIPT) == 290
TICKS = PERIOD * len(SCRIPT)
STORES = {u+d: (d*PERIOD-7, inv) for u, d, inv, _, _, _ in LINKS}
RELOADS = {l[3] for l in LINKS}
GATES = {22, 74, 139, 211, 287}


def outputs(p: int, q: int, alter: bool) -> tuple[int, ...]:
    if alter:
        return (1, 0, 1, 0, 1)
    a = 1-(p & q)
    return (a, (1-p) | q, a, (1-q) | p, a)


def compare(x: int, source: int, delay: int, invert: int, reload: int, end: int) -> None:
    """Compare raw edits, isolated record edits, and record restorations."""
    for sent in (0, 1):
        row = evolve(block("imply") | (x << 272), 8)
        assert row >> 264 & 1 == 0
        y = evolve(put(row, 264, sent), 264)
        assert y >> 5 & 1 == 1-sent
        for op in SCRIPT[source+1:source+delay]:
            y = fast(op, y)
        j = delay*272-7
        assert y & 63 == 0 and y >> (j-1) & 1 == sent ^ invert
        for kept in (0, 1):
            z = put(y, j-1, kept ^ invert)
            for op in SCRIPT[source+delay:reload]:
                z = fast(op, z)
            assert z & 127 == 64*kept
            for op in SCRIPT[reload:end]:
                z = fast(op, z)
            assert z & 127 == 32*(1-kept)
            assert drive(z, COMMANDS["imply"][0], 8) & 1 == 1-kept


def replay(pair: str, alter: bool = False, cycles: int = 1,
           show: bool = False, checks: bool = False) -> tuple[int, list[int]]:
    p, q = map(int, pair)
    assert not alter or pair == "11"
    x = (BASE+p+2*q) << 6
    vals = outputs(p, q, alter)
    operands = (1-p, 1-p, 1-q, 1-q)
    reports = []
    for epoch in range(cycles):
        if show:
            print(f"Cycle {epoch+1}, highest occupied site {x.bit_length()}")
        flag = 1
        final = None
        for i, op in enumerate(SCRIPT):
            if epoch == 0 and i == 28 and alter:
                assert x >> 1624 & 1 == 1
                x = put(x, 1624, 0)
            assert x & 63 == 32*(1-flag)
            data = x >> 6 & 1
            result = gate(op, flag, data)
            if epoch == 0:
                if i == 0:
                    assert data == p
                if i == 2:
                    assert data == q
                if i == 4:
                    assert x >> 1080 & 1 == p and x >> 536 & 1 == q
                if i == 22:
                    assert flag == 1 and data == result == 1-(p & q)
                for k, (u, d, inv, load, stop, test) in enumerate(LINKS):
                    if i == u and checks and not alter and pair == test:
                        compare(x, u, d, inv, load, stop)
                    if i == u+d:
                        j = 272*d-7
                        assert flag == 1 and x >> (j-1) & 1 == vals[k] ^ inv
                    if i == load:
                        assert (flag, data, result) == (1, vals[k], vals[k])
                    if i == stop:
                        assert (flag, data, result) == (vals[k], operands[k], vals[k+1])
            if i in STORES:
                j, _ = STORES[i]
                if show:
                    print(f"  tick {272*i:5}   site {j} = {x >> (j-1) & 1}")
            if i in RELOADS:
                assert flag == 1 and result == data
            if show and (i in GATES or i in RELOADS):
                kind = "reload" if i in RELOADS else "gate  "
                print(f"  tick {272*i:5}   {kind}    prior {flag}    site 7 = {data}"
                      f"    tick {272*i+8:5} site 1 = {result}")
            if i == 287:
                final = result
            nxt = SCRIPT[(i+1) % len(SCRIPT)]
            row = tile(op, nxt) | (x << 544)
            for t in range(PERIOD):
                width = 544-t
                assert (row >> (width-26) & ((1 << 26)-1) == MARK) == (t == 8)
                if t == 8:
                    assert row >> width & 1 == result
                watch = row >> (width-34) & ((1 << 40)-1) == READER
                assert watch == (i == 288 and t == 0 and final == 0)
                if watch:
                    reports.append(TICKS*epoch + PERIOD*i + t)
                row = evolve(row, 1)
            assert row & ((1 << 272)-1) == block(nxt)
            x = row >> 272
            flag = result
        assert flag == 1 and x & 63 == 0 and x.bit_length() == 62+(epoch+1)*TICKS
        if epoch == 0:
            assert reports == ([78336] if pair == "11" and not alter else [])
    if show:
        print("Detector ticks", reports)
    return x, reports


def check() -> None:
    for pair in ("00", "01", "10"):
        replay(pair, checks=True)
    x, _ = replay("11", checks=True)
    y, _ = replay("11", alter=True)
    assert (x ^ y).bit_length() == 72889
    print("Verified four ordinary orbits, one isolated edit and sixteen local comparisons.")
    print("All controller markers and detector times agree over the full first cycle.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pair", nargs="?", default="11", choices=("00", "01", "10", "11"))
    parser.add_argument("--alter", action="store_true", help="clear site 1625 once on input 11")
    parser.add_argument("--cycles", type=int, default=1)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.alter and args.pair != "11":
        parser.error("--alter compares to input 11")
    if args.cycles <= 0:
        parser.error("cycles must be positive")
    if args.check:
        check()
    else:
        replay(args.pair, args.alter, args.cycles, show=True)
