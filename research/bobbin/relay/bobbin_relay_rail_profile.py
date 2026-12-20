"""A generated Rule 30 bit concealed by arbitrarily many five-state writes.

Use inverse scans for the sparse dates in the Lean proof. The table check
works on vertical trits. The orbit replay starts from actual input bits and
applies the first forward tick, followed by scans of the entire ray prefix.
"""
from __future__ import annotations

import argparse
from itertools import product

from research.bobbin.relay.bobbin_relay_rail import (
    INSTRUCTION, LIMIT, PERMS, REGISTER, code, compile_prefix, fill, move, previous,
)

HEADER = (0xAA5B, 0xAA59)
EVEN = ("0202121002021212", "0202121002021210")
ODD = ("2120202212022212", "2120202212020202")
WAIT = "212020221202"
RELEASE = (4, 1)


def profile(word: int, width: int, incoming: str = "0"*16) -> str:
    """Vertical profile at a cut after scanning width cells."""
    out = []
    for q in incoming:
        word, trit = previous(word, width, int(q))
        out.append(str(trit))
    return "".join(out)


def check_cycle() -> None:
    """Test every one of the 27 unknown arriving triples."""
    for y, v in product(range(2), repeat=2):
        header = move(HEADER[y], 1) ^ ((v ^ y) << 3)
        trits = profile(header, 21)
        # Two startup transitions and four steps through the recurring orbit.
        for i, target in enumerate((None, EVEN[1-v], ODD[1-v], EVEN[v], ODD[v], EVEN[1-v])):
            assert trits[:3] == ("212" if i % 2 else "020")
            register = REGISTER[1 if i % 2 else 3]
            results = {
                profile(register, 36, trits[3:] + "".join(tail))
                for tail in product("012", repeat=3)
            }
            assert len(results) == 1
            trits = results.pop()
            assert target is None or trits == target


def prefix(n: int, continuation: str) -> tuple[int, int]:
    """All initial rays from 21 onward required for the chosen reads."""
    if n < 0 or not continuation:
        raise ValueError("need n >= 0 and at least one fresh instruction")
    stock = compile_prefix(continuation)
    for q in reversed(WAIT):
        stock = fill(stock, int(q))
    count = 4*n + 5
    for _ in range(count):
        stock = (fill(fill(fill(stock, 0), 1), 2) << 36) | INSTRUCTION
    width = 36*(count + len(continuation))
    return previous(stock, width)[0] << 21, width + 21


def replay(y: int, n: int, continuation: str, *, replace: int | None = None):
    """Return all written labels and the first fresh raw XOR output."""
    v = y if replace is None else replace
    raw, width = prefix(n, continuation)
    x = raw | HEADER[y]
    assert (x >> 2) & 1 == 0
    x = move(x, 1) & ((1 << width) - 1)
    assert (x >> 3) & 1 == y
    x ^= (v ^ y) << 3
    cut, seen, state = 21, [], 1

    def advance(word: int, steps: int) -> int:
        for _ in range(steps):
            word, _ = previous(word, width)
        return word

    for _ in range(4*n + 5):
        x = advance(x, 3)
        state = PERMS[0][state]
        assert (x >> cut) & LIMIT == REGISTER[state]
        seen.append(state)
        cut += 36
    assert profile(x, cut) == ODD[v]
    assert (advance(x, 13) >> (cut-1)) & 1 == 1-v
    x = advance(x, 12)
    state = RELEASE[v]
    released = []
    for bit in map(int, continuation):
        assert (x >> (cut+2)) & 1 == bit
        x = advance(x, 3)
        state = PERMS[bit][state]
        assert (x >> cut) & LIMIT == code(state, bit)
        if not released:
            result = (x >> (cut+3)) & 1
            assert result == v ^ bit
        released.append(state)
        cut += 36
    return seen, released, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, default=2)
    parser.add_argument("--continuation", default="10110")
    args = parser.parse_args()
    check_cycle()
    for y, v in product(range(2), repeat=2):
        seen, released, result = replay(y, args.n, args.continuation, replace=v)
        print(f"y={y} v={v} visible={''.join(map(str, seen))} "
              f"released={''.join(map(str, released))} xor={result}")


if __name__ == "__main__":
    main()
