"""Read one generated entry or evaluate a gate on the five Bobbin rules.

All crossed terms share one pair of continuation banks. At release,
at most one pair may match 01. The two compilers guarantee this.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import natural, timer
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import sweep
from research.forward_loom_bobbin.release.forward_loom_bobbin_release import REVERSE, raw, renew_timer
from research.forward_loom_bobbin.switch.forward_loom_bobbin_switch import banks, resume
from research.general.rule30.rule30 import binary

PACKETS = (
    ("100200022220000210110000100002000010002200022200020000220001111",
     "2222111021100001000021011000010000200001000220002200020000220001111"),
    ("1022220011102221022010222001110222002221100210110000221010000220001111",
     "10111022011101102221100111022011102110010001000220002200020000220001111"),
)
FLIP = str.maketrans("01", "10")


def query(gate, bits):
    """Four fixed-width clauses. Enabled clauses choose the literal polarities."""
    natural(gate)
    if gate > 15 or len(binary(bits)) != 2:
        raise ValueError("expected a gate from 0 to 15 and two bits")
    a, b = map(int, bits)
    return "".join(f"{a ^ (k//2)}{1 ^ b ^ (k%2)}" if gate & (1 << k) else bits[0]*2
                   for k in range(4))


def address(n, bits, index):
    natural(n, index)
    if index >= len(binary(bits)):
        raise ValueError("index outside the row")
    return "".join(str(int(i != index) ^ (n % 2))+b for i, b in enumerate(bits))


def term(pair, odd):
    a, b = map(int, pair)
    fixed = "222" if odd else "111"
    return (str(a+1)+str(b+1)+fixed+str(2-a)+str(2-b)+fixed.translate(REVERSE))


def parts(n, x, y, row):
    side = timer(n)
    if len(binary(row)) % 2:
        raise ValueError("expected pairs of bits")
    front = banks(x, y, (2, 3), PACKETS)+"11"
    if n % 2:
        front = front.translate(REVERSE)
    middle = "".join(term(row[i:i+2], n % 2) for i in range(0, len(row), 2))
    return (raw(side.fill(1)), raw(front), raw(middle),
            raw(("11222" if n % 2 else "22111")+side.fill(4)))


def install(n, x, y, row):
    return "".join(parts(n, x, y, row))


class Reading(NamedTuple):
    tick: int
    first: int
    row: str


class Trace(NamedTuple):
    rows: tuple[Reading, ...]
    tick: int
    queue: str


def replay(n, x, y, row):
    """Run all binary commands and verify each generated term and continuation."""
    left, code, middle, right = parts(n, x, y, row)
    q = deque(left+code+middle+right)
    t = 0
    rows = []
    for _ in range(n+1):
        d = len(left)+len(code)
        if (t+d) % 5:
            raise AssertionError("misaligned terms")
        slots = "".join(q)[d:d+len(middle)]
        current = ""
        for j in range(0, len(slots), 50):
            fields = tuple((X, Y).index(slots[j+i:j+i+5]) for i in (0, 5, 25, 30))
            if fields[2:] != (1-fields[0], 1-fields[1]):
                raise AssertionError("missing complement")
            current += str(fields[0])+str(fields[1])
        if current != row:
            raise AssertionError("incorrect generated row")
        rows.append(Reading(t, t+d+2, current))
        t = sweep(q, t)
        left = renew_timer(left)
        row = row.translate(FLIP)
    generated = rows[-1].row
    count = sum(generated[j:j+2] == "01" for j in range(0, len(generated), 2))
    if count > 1:
        raise ValueError("multiple matches at the deadline")
    for _ in range(7):
        t = sweep(q, t)
    t = resume(q, t, (x, y)[count])
    return Trace(tuple(rows), t, "".join(q))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("bits")
    parser.add_argument("x", help="binary destination on zero")
    parser.add_argument("y", help="binary destination on one")
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--gate", type=int)
    choice.add_argument("--index", type=int)
    args = parser.parse_args()
    operands = (query(args.gate, args.bits) if args.gate is not None
                else address(args.n, args.bits, args.index))
    trace = replay(args.n, args.x, args.y, operands)
    for reading in trace.rows:
        print(reading)
    print(f"tick {trace.tick}, phase {trace.tick % 5}, queue {trace.queue!r}")
