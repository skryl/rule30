"""A periodic stationary Rule 30 program with a live data input.

Each 272-tick instruction consumes the preceding result and the
current bit at site 7. Both bits come from the evolving row.
"""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.quad.station.quad_station import (BODY, MARK, PERIOD, SENSOR, STATE_ONE, bits, carrier,
                          commands, drive, evolve, from_sample, rewind)

COMMANDS = {
    "clear": (0xF0, 0),
    "erase": (0xD8, 0),
    "and": (0xB0, 0),
    "keep": (0xF1, 0xE),
    "invert": (0xBC, 0),
    "nand": (0xF4, 8),
    "imply": (0xD2, 0xC),
    "set": (0xDE, 0),
}
RECOVER = 0x549FFFD
RESPONSE = 0x240000


def gate(op: str, p: int, q: int) -> int:
    return {"clear": 0, "erase": p & (1-q), "and": p & q, "keep": p,
            "invert": 1-p, "nand": 1-(p & q), "imply": (1-p) | q, "set": 1}[op]


@lru_cache(maxsize=12)
def program(script: tuple[str, ...], rounds: int) -> tuple[int, int]:
    """Build the needed prefix of the periodic controller once."""
    field = [1]
    for k in reversed(range(rounds + 1)):
        field = commands(field, 27, RECOVER, RESPONSE)
        for _ in range(21):
            field = commands(field[1:], 10, 509, 0)
        field = bits(BODY, 14) + rewind(field, BODY | (STATE_ONE << 14), 17)
        field = bits(SENSOR, 34) + rewind(field, SENSOR, 10)
        field = commands(field, 8, *COMMANDS[script[k % len(script)]])
    width = PERIOD * (rounds + 1)
    assert len(field) == width + 1
    return sum(b << (width - 1 - i) for i, b in enumerate(field[:width])), width


def cycle(op: str, x: int) -> int:
    z = drive(x, COMMANDS[op][0], 8)
    return drive(from_sample(z), RECOVER, 27)


@lru_cache(maxsize=8)
def block(op: str) -> int:
    return program((op,), 0)[0]


def signature(op: str, prior: int) -> int:
    return (block(op) >> (PERIOD-34)) | ((1-prior) << 39)


def fast(op: str, x: int) -> int:
    return evolve(block(op) | (x << PERIOD), PERIOD)


def toggle_tests(row: int, width: int, op: str) -> None:
    """Each copy starts at the preceding read, with site 1 alone replaced."""
    for p in (0, 1):
        altered = (row & ~(1 << width)) | (p << width)
        front = evolve(altered, 264)
        i = width - 264
        assert (front >> i) & 63 == (1-p) << 5
        for q in (0, 1):
            pair = (front & ~(1 << (i + 6))) | (q << (i + 6))
            after = evolve(pair, 8)
            assert (after >> (i - 8)) & 1 == gate(op, p, q)
            assert after >> (i - 8 - 26) & ((1 << 26) - 1) == MARK


def replay(script: tuple[str, ...], p: int, data: int, rounds: int,
           show: bool = False) -> str:
    field, width = program(script, rounds)
    x = ((1-p) << 5) | (data << 6)
    row = field | (x << width)
    out = []
    patterns = {signature(o, b): (o, b) for o in COMMANDS for b in (0, 1)}
    assert len(patterns) == 16
    if show:
        print("step    tick    op      prior   data   result    sites 6..21")
    for n in range(rounds):
        op = script[n % len(script)]
        assert row >> width == x and (x & 63) == (1-p) << 5
        q = x >> 6 & 1
        b = gate(op, p, q)
        out.append(str(b))
        if show:
            print(f"{n:4} {n*PERIOD+8:7}    {op:6}   {p:3}   {q:4}    {b:4}       "
                  f"{x >> 5 & 0xffff:04x}")
        for k in range(PERIOD):
            observed = row >> (width-34) & ((1 << 40)-1)
            assert patterns.get(observed) == ((op, p) if k == 0 else None)
            marker = row >> (width-26) & ((1 << 26)-1)
            assert (marker == MARK) == (k == 8), (op, n, k)
            if k == 8:
                assert row >> width & 1 == b
                if n + 1 < rounds:
                    toggle_tests(row, width, script[(n+1) % len(script)])
            if k == 245:
                assert carrier(row >> width, 1-b)
            row = evolve(row, 1)
            width -= 1
        assert fast(op, x) == cycle(op, x)
        x = cycle(op, x)
        assert row >> width == x and x & 63 == (1-b) << 5
        p = b
    return "".join(out)


ADDRESSES = (
    42, 65, 96, 122, 152, 214, 256, 278, 435, 510,
    558, 594, 771, 835, 880, 917, 939, 1085, 1113, 1136,
    1187, 1211, 1290, 1329, 1366, 1396, 1427, 1472, 1536, 1577,
    1620, 1789, 1883, 1911, 2057, 2088, 2113, 2141, 2186, 2701,
)


def lag(slot: int | None, show: bool = False) -> None:
    """On implication, wait for the first zero prior. Edit only one bit at tick 4080."""
    op = "imply"
    target = 89 if slot is None else 17+slot
    a = 19 << 6
    # Exactly 306 controller bits let us inspect the 40-site watch for a whole round.
    prefix, width = program((op,), 1)
    prefix >>= width - (PERIOD + 34)
    for n in range(target+1):
        if n == 15 and slot is not None:
            j = ADDRESSES[slot]
            assert a.bit_length() == 11 + 15*PERIOD
            assert a >> (j-1) & 1
            a ^= 1 << (j-1)
            if show:
                print(f"Clear site {j} at tick {15*PERIOD}.")
        p, q = 1 - (a >> 5 & 1), a >> 6 & 1
        assert p == int(n < target)
        if n < target:
            assert q == int(n+1 < target)
        if show:
            print(f"step {n:2} at tick {n*PERIOD:5}  prior {p}  site 7 {q}")
        row = prefix | (a << (PERIOD+34))
        for k in range(PERIOD):
            watched = row >> (PERIOD-k) & ((1 << 40)-1)
            assert (watched == signature(op, 0)) == (n == target and k == 0)
            if k == 8 and n < target:
                assert row >> (PERIOD+34-k) & 1 == q
            row = evolve(row, 1)
        a = fast(op, a)
        assert row >> 34 == a
    if show:
        print(f"First report at tick {target*PERIOD}.")


def check() -> None:
    for op in COMMANDS:
        for x in range(32):
            w = x << 5
            p, q = 1-(x & 1), x >> 1 & 1
            assert drive(w, COMMANDS[op][0], 8) & 1 == gate(op, p, q)
    for script in (tuple(COMMANDS), ("nand",), ("imply",), ("keep", "invert")):
        for p in (0, 1):
            for data in (0, 1, 42, 0x12345678):
                replay(script, p, data, 12)
    lag(None)
    for i in range(len(ADDRESSES)):
        lag(i)
    print("Verified 256 gate rows, 384 ordinary instructions and their diagnostic copies.")
    print("Verified all 40 delays and the first ordinary report at tick 24208.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ops", choices=tuple(COMMANDS), nargs="*", default=None)
    parser.add_argument("--prior", type=int, choices=(0, 1), default=1)
    parser.add_argument("--word", type=lambda s: int(s, 0), default=42)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--lag", metavar="SLOT", help="ordinary, or an address index from 0 to 39")
    args = parser.parse_args()
    if args.word < 0 or args.rounds < 0:
        parser.error("word and rounds must be nonnegative")
    if args.check:
        check()
    elif args.lag:
        if args.lag == "ordinary":
            lag(None, True)
        elif args.lag.isdigit() and int(args.lag) < len(ADDRESSES):
            lag(int(args.lag), True)
        else:
            parser.error("--lag needs ordinary or an integer in 0..39")
    else:
        print("Output", replay(tuple(args.ops or ["nand"]), args.prior, args.word,
                               args.rounds, True))
