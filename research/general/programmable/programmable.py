#!/usr/bin/env python3
"""Replay all 512 autonomous programs from their checked Lean constants."""

from __future__ import annotations

from research import REPO_ROOT
import argparse
from pathlib import Path
import re


PERIOD = 2048


def read_programs() -> tuple[tuple[int, ...], ...]:
    """Transpose the bit columns from the theorem file back into 43-bit words."""
    text = (REPO_ROOT / "Rule30" / "Programmable.lean").read_text()
    entries = re.findall(r"\| (true|false), (\d+) => (0x[0-9a-f]{64})", text)
    columns = {(mode, int(i)): int(value, 16) for mode, i, value in entries}
    assert len(entries) == len(columns) == 86
    return tuple(tuple(sum(((columns[mode, i] >> op) & 1) << i for i in range(43))
                       for op in range(256)) for mode in ("false", "true"))


PROGRAMS = read_programs()


def word(dual: bool, opcode: int, bits: str) -> int:
    """The low bit is the leftmost physical cell. Supply bits in ABCDZ order."""
    if len(bits) != 5 or set(bits) - set("01"):
        raise ValueError("expected five binary digits ABCDZ")
    if not 0 <= opcode < 256:
        raise ValueError("the opcode must fit in eight bits")
    return int(bits, 2) | PROGRAMS[dual][opcode] << 5


def advance(x: int, ticks: int = PERIOD) -> int:
    """Evolve exactly the part of the row at or to the right of the target."""
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def expected(dual: bool, opcode: int, x: int) -> int:
    a, b, c, d = ((x >> i) & 1 for i in (4, 3, 2, 1))
    if dual:
        f = (opcode >> (4 + a + 2*b)) & 1
        g = (opcode >> (b + 2*d)) & 1
        return x ^ (f << 1) ^ g
    return x ^ ((opcode >> (a + 2*b + 4*c)) & 1)


def check() -> None:
    for dual in (False, True):
        for opcode in range(256):
            for low in range(32):
                x = word(dual, opcode, f"{low:05b}")
                assert advance(x) == expected(dual, opcode, x), (dual, opcode, low)
    print("Checked all 16,384 program and register combinations.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("opcode", nargs="?", type=lambda x: int(x, 16), default=0xFC)
    parser.add_argument("bits", nargs="?", default="00000", help="five bits ABCDZ")
    parser.add_argument("--single", action="store_true", help="one three-input predicate")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--check", action="store_true", help="verify all 16,384 states")
    parser.add_argument("--programs", type=Path, help="compare the search output with Lean")
    args = parser.parse_args()
    if args.programs:
        rows = [tuple(map(int, line.split())) for line in args.programs.read_text().splitlines()]
        assert rows == [(mode, op, x) for mode, programs in enumerate(PROGRAMS)
                        for op, x in enumerate(programs)]
        print("Matched all 512 Lean programs.")
    if args.check:
        check()
        return
    if args.programs:
        return
    dual = not args.single
    x = word(dual, args.opcode, args.bits)
    print("Initial sites 0 through 47 ", f"{x:048b}"[::-1])
    print(" tick  ABCDZ")
    for i in range(args.rounds + 1):
        print(f"{i*PERIOD:5d}  {x & 31:05b}")
        if i != args.rounds:
            nxt = advance(x)
            assert nxt == expected(dual, args.opcode, x)
            x = nxt


if __name__ == "__main__":
    main()
