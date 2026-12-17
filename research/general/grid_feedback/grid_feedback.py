"""Replay fixed-site Rule 30 feedback after any of 256 three-input programs.

Only the initial row is supplied. The single-cell sensitivity checks use
separate diagnostic copies of intermediate rows.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import re

from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


ROOT = Path(__file__).resolve().parents[3] / "Rule30"
PARITY = 0x6996


@cache
def planes(chain):
    """Read toggles from the Lean witnesses, one plane per program position."""
    stem = "Chain" if chain else "RelayCode"
    path = ROOT / f"GridFeedback{stem}.lean"
    witness = path.read_text().split("| _ => 0", 1)[0]
    rows = re.findall(r"^ +\| (\d+) => (0x[\da-f]+|0)$", witness, re.M)
    width, keys = (22, 256) if chain else (39, 65536)
    if len(rows) != width:
        raise ValueError(f"expected {width} program positions in {path}")
    columns = []
    for index, (i, digits) in enumerate(rows):
        value = int(digits, 0)
        if index != int(i) or value.bit_length() > keys:
            raise ValueError(f"invalid program position {i} in {path}")
        columns.append(value)
    return tuple(columns)


@cache
def toggles(key, chain=True):
    if not 0 <= key < (256 if chain else 65536):
        raise ValueError("truth table out of range")
    return "".join(str(z >> key & 1) for z in planes(chain))


def relay(key, assignment, tail=""):
    """Four-input installation with the first result at tick 49."""
    if not 0 <= assignment < 16:
        raise ValueError("expected a four-bit assignment")
    b = f"{assignment:04b}"[::-1]
    return g.packet(0, b[:3], b[3] + toggles(key, False) + tail)


def install(key, bits, tail=""):
    """Place the five physical bits at -70, -71, -72, -73 and -74."""
    if len(bits) != 5:
        raise ValueError("expected exactly five raw bits")
    x, *_ = g.binary(bits)
    prefix = toggles(PARITY, False)[:38]
    word = "0" + prefix + toggles(key) + str(1 - x) + bits[1:] + tail
    return g.packet(0, "000", word)


def station(at, t):
    return next(g.run(at, t, -6, 11)).advance(t)


def enabled(x):
    return x[2] | x[3]


def masks(x):
    left = (x[4] | x[5]) & (x[3] ^ x[2] ^ 1)
    right = (x[3] | x[4]) & (x[2] ^ left ^ 1)
    return left, right


def responds(x):
    return x.advance(2)[1] ^ x.flip(1).advance(2)[1]


def check_relay():
    """All four-input tables and settings of the first two fresh digits."""
    mask = (1 << 65536) - 1
    for s in range(16):
        b = f"{s:04b}"[::-1]
        f = gp.toggle_word(16, s)
        outputs = {}
        for q, r in product(range(2), repeat=2):
            base = g.packet(0, b[:3], b[3] + "0" * 39 + f"{q}{r}")
            row = [base(i) * mask for i in range(-52, 55)]
            for j, plane in enumerate(planes(False)):
                row[42 - j] ^= plane
            x = gp.evolve(row, 49)
            y = gp.evolve(x, 2)
            z = gp.evolve(y, 1)
            if x[4] != f or (x[5] | x[6]) != mask or y[4] != f:
                raise AssertionError(("first link", s, q, r))
            if z[2] != y[2] ^ (f | y[3]):
                raise AssertionError(("lateral gate", s, q, r))
            outputs[q, r] = y[2], y[3]
        for q in range(2):
            a, side = outputs[q, 0]
            if outputs[q, 1] != (a ^ mask, side) or outputs[1 - q, 0][1] != (side ^ mask):
                raise AssertionError(("fresh digits", s, q))
    return 65536 * 16 * 4


def check_chain():
    """Every three-input table on all five-bit inputs, with isolated flips."""
    for key in range(256):
        table, inverted = {}, Counter()
        for h in range(32):
            bits = f"{h:05b}"[::-1]
            x, y, z, r, v = g.binary(bits)
            a = z ^ (x & y)
            b = (key >> (h % 8) & 1) ^ (r & a) ^ v
            src = install(key, bits)
            if any(src(-70 - j) != int(d) for j, d in enumerate(bits)):
                raise AssertionError(("input", key, bits))
            first = station(src, 71)
            second = first.advance(2)
            final = second.advance(2)
            if (first[1], second[1], final[1]) != (x, a, b):
                raise AssertionError(("output", key, bits))
            if (second[3], final[3]) != (x, a):
                raise AssertionError(("carry", key, bits))
            if (responds(first), responds(second)) != (1, x | y):
                raise AssertionError(("two-tick response", key, bits))
            table[h] = second, final
            inverted[z, v] += final[1] ^ final.advance(2)[3]
        for h, rows in table.items():
            for j, row in enumerate(rows):
                other = table[h ^ (2 << (2 * j))][j]
                changes = (row[1] ^ other[1], enabled(row) ^ enabled(other))
                if changes != (row[3], 1 - row[3]) or row.step()[2] == other.step()[2]:
                    raise AssertionError(("routing", key, h, j))
        if set(inverted.values()) != {3}:
            raise AssertionError(("third carry", key))
    return 256 * 32


def histogram(key, assignment, j, n, tail=""):
    """Count actual link patterns at turns j+2 through j+n+1.

    Vary only the 2n positions that first reach the control cells. The
    packed enumeration is exponential, so the replay limits n to nine.
    """
    if j < 0 or not 1 <= n <= 9:
        raise ValueError("use a nonnegative start and one to nine turns")
    src = relay(key, assignment, tail)
    count = 1 << (2 * n)
    mask = (1 << count) - 1
    start = 53 + 2 * j
    end = start + 2 * (n - 1)
    lo, hi = 2 - end, 3 + end
    row = [mask * src(i) for i in range(lo, hi + 1)]
    for i in range(2 * n):
        row[-50 - 2 * j - i - lo] ^= gp.toggle_word(2 * n, i)
    row = gp.evolve(row, start)
    groups = {"": mask}
    for t in range(start, end + 1, 2):
        index = 2 - lo - t
        flag = row[index] | row[index + 1]
        groups = {p + d: v & selector for p, v in groups.items()
                  for d, selector in (("0", mask ^ flag), ("1", flag))}
        row = gp.evolve(row, 2)
    return {p: v.bit_count() for p, v in groups.items()}


def reading(key, bits, data, switches):
    """Actual enable at the common comparison date for interleaved data."""
    if len(switches) != len(data) + 1 or not data:
        raise ValueError("supply one more switch than data bits")
    tail = "".join(b + a for a, b in zip(data, switches)) + switches[-1]
    return station(install(key, bits, tail), 77 + 2 * len(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--key", type=lambda n: int(n, 0), default=0x96)
    parser.add_argument("--bits", default="01110", help="five raw cells in x,y,z,r,v order")
    parser.add_argument("--tail", default="")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        print(f"Four-input cases {check_relay():,}")
        print(f"Five-cell cases {check_chain():,}")
        return
    x = station(install(args.key, args.bits, args.tail), 71)
    print("Program toggles", toggles(args.key))
    print("Physical input", args.bits)
    print("Tick   register   lateral   carried   enable   two-tick response")
    for i in range(3):
        print(f"{71 + 2*i:4}   {x[1]:8}   {x[2]:7}   {x[3]:7}   {enabled(x):6}   {responds(x):17}")
        x = x.advance(2)


if __name__ == "__main__":
    main()
