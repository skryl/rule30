"""Choose any two-input halt predicate on the original Bobbin queue.

X and Y regenerate one another until the deadline. The seven control
records select the predicate on the bits then present. A diagnostic
replacement, if requested, touches only the two generated records.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, P, TABLE, W, X, Y
from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import natural, timer
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import sweep
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.general.rule30.rule30 import binary

PROGRAMS = (
    "20A0B0200", "00A2B0111", "10A1B1000", "21A1B1100",
    "22A2B2200", "11A1B2100", "22A2B2020", "10A2B1111",
    "20A2B1000", "11A1B1000", "11A1B2011", "01A1B0110",
    "11A1B0001", "10A1B2100", "10A1B0101", "10A2B1011",
)
RECORDS = P, X, Y, B, W
REVERSE = str.maketrans("12", "21")


def raw(digits):
    return "".join(RECORDS[int(d)] for d in digits)


def card(remaining, gate, bits):
    natural(remaining, gate)
    if gate >= 16 or len(binary(bits)) != 2:
        raise ValueError("expected a gate from 0 to 15 and two bits")
    program = PROGRAMS[gate]
    if remaining % 2:
        program = program.translate(REVERSE)
    a, b = ("12"[int(bit)] for bit in bits)
    return raw(program.replace("A", a).replace("B", b))


def seed(n, gate, bits):
    body = card(n, gate, bits)
    side = timer(n)
    return raw(side.fill(1))+body+raw(side.fill(4))


def renew_timer(wing):
    return "".join(TABLE[j % 5] for j, c in enumerate(wing) if c == "1")


def deadline(n, gate, bits):
    """Compute the exact n+13 sweep boundary without a full source replay."""
    body = card(n, gate, bits)
    side = timer(n)
    left, right = raw(side.fill(1)), raw(side.fill(4))
    tick = 0
    for _ in range(n+1):
        tick += len(left)+len(body)+len(right)
        left, right = renew_timer(left), renew_timer(right)
    pair = bits.translate(str.maketrans("01", "10")) if n % 2 else bits
    state = scan(0, B+card(0, gate, pair)+4*B)
    for _ in range(12):
        tick += sum(len(TABLE[r]) for r in state.ones)
        state = send(*state)
    return tick


class Reading(NamedTuple):
    tick: int
    first: int
    second: int
    bits: str


class Trace(NamedTuple):
    rows: tuple[Reading, ...]
    tick: int
    queue: str
    period: int

    @property
    def halted(self):
        return not self.queue


def replay(n, gate, bits, replace=None):
    """Run actual binary commands, then check for exact queue and phase return.

    replace=(s, pair) sets the generated X/Y records at sweep s, 0 <= s <= n.
    No residue FIFO is used for the dynamics or for deciding the outcome.
    """
    q = deque(seed(n, gate, bits))
    if replace is not None:
        at, pair = replace
        natural(at)
        if at > n or len(binary(pair)) != 2:
            raise ValueError("expected two replacement bits at or before release")
    left = raw(timer(n).fill(1))
    t = 0
    rows = []
    for m in range(n+1):
        # Maintain a separate copy of the left timer solely to locate the slots.
        offset = len(left)
        if (t % 5 or offset % 5 or
                "".join(q)[offset:offset+45] != card(n-m, gate, bits)):
            raise AssertionError("unexpected phase or register page")
        if replace is not None and m == at:
            bits = pair
            for d, bit in zip((11, 21), bits):
                q[offset+d] = "1" if bit == "0" else "0"
                q[offset+d+1] = bit
        a, b = offset+12, offset+22
        rows.append(Reading(t, t+a, t+b, q[a]+q[b]))
        if rows[-1].bits != bits:
            raise AssertionError("wrong operand")
        t = sweep(q, t)
        left = renew_timer(left)
        bits = "".join("1" if c == "0" else "0" for c in bits)
    for _ in range(12):
        t = sweep(q, t)
    end = t
    final = "".join(q)
    for _ in range(2):
        t = sweep(q, t)
    if t % 5 != end % 5 or "".join(q) != final:
        raise AssertionError("queue and phase did not recur")
    return Trace(tuple(rows), end, final, t-end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of autonomous complements")
    parser.add_argument("gate", type=int, help="halt mask, bit 2*A+B")
    parser.add_argument("bits", help="two initial bits")
    parser.add_argument("--replace", nargs=2, metavar=("SWEEP", "BITS"))
    args = parser.parse_args()
    edit = (int(args.replace[0]), args.replace[1]) if args.replace else None
    trace = replay(args.n, args.gate, args.bits, edit)
    for row in trace.rows:
        print(row)
    print(f"tick {trace.tick}, queue {trace.queue!r}, period {trace.period}")
