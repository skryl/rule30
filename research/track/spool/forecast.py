"""One-bit stop prediction on the original universal Track payload.

Read a literal from the compressed incoming binary tape *before*
executing the controller. Replay the independent substitution and
compare the result with the four-cell DecY examples from Lean. The
board sizes and dates are computed, not physically simulated here.
"""
from dataclasses import dataclass

from research.double_relay.bobbin_universal_binary.double_relay_bobbin_universal_binary import (
    Binary, PROGRAM, State, counter, encode, index, tape,
)


PIN = 162321


def selected(layout, root, j=PIN):
    """Return (strip length, literal source position, bit) using lengths only."""
    if j < 0:
        raise ValueError("negative strip position")
    n = root.bits
    if not n:
        return 0, None, 0
    stride = 4*(n & -n)
    offset = stride//2
    length = (n+stride-1-offset)//stride
    if j >= length:
        return length, None, 0
    # X1 has its high at offset 1, X0 at offset 0.
    site = 8*(stride*j+offset)+1
    return length, site, tape.source_bit(layout, root, site)


@dataclass(frozen=True)
class Check:
    pc: int
    label: int
    bits: int
    letters: int
    site: int
    bit: int
    first: int
    pulses_from: int


def compare(pc, *, previous=False):
    """Set up a check directly, or obtain it by executing the prior command."""
    if pc not in (1, 61):
        raise ValueError("choose interpreter label 1 or 61")
    layout = Binary()
    s = State(pc, 1, 0)
    cells = tuple(c._replace(phase="check") for c in counter.encode(s, 1))
    ids = tuple(map(index, cells))
    if previous:
        root = tape.advance(layout, encode(layout, s)).word
        assert tape.read(layout, root) == ids
    else:
        root = tape.initial(layout, ids)
        assert root.bits == 5*layout.N + 84*layout.B

    length, site, bit = selected(layout, root)
    # Neither of these reference paths determines which literal to test.
    out = tape.advance(layout, root).word
    actual = tape.read(layout, out)
    result = counter.step(PROGRAM, cells)
    assert actual == tuple(map(index, result))
    first = 3 + 3*actual[0]
    assert selected(layout, root, first)[2] == 1
    assert bit == (first == PIN) == (PROGRAM[result[0].pc][0] == "halt")
    date = 216*(2*layout.N + 6*length + 4)+21
    return Check(pc, result[0].pc, root.bits, length, site, bit, first, date)


def main():
    for previous in (False, True):
        print("After a generated rewrite" if previous else "Direct check array")
        a, b = (compare(pc, previous=previous) for pc in (1, 61))
        assert a.bits == b.bits and a.site == b.site and a.pulses_from == b.pulses_from
        print(f"  {a.bits:,} bits, {a.letters:,} selected, source position {a.site:,}")
        for c in (a, b):
            train = f"every 17 ticks from {c.pulses_from:,}" if c.bit else "silent"
            print(f"  PC {c.pc} → {c.label}  first 1 at {c.first:,}  bit {c.bit}  {train}")


if __name__ == "__main__":
    main()
