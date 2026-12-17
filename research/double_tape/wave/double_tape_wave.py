#!/usr/bin/env python3
"""Check the infinite zero-digit wake and replay its one-site first reply."""
from argparse import ArgumentParser
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import digits, word
from research.double_tape.gapped.double_tape_gapped import stock
from research.double_tape.infinite.double_tape_infinite import BLOCKS, CYCLE, PRE, block, key, patch
from research.double_tape.panel.double_tape_panel import Panel, edge, slot
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

TAG = "0011101110"
MODE = (0x5722, 0x05FF)


def certificates():
    """Check all raw upper states, all write positions and all tag phases."""
    for q in range(2):
        for high in range(1 << 14):
            x = (high << 2) | 2 | q
            for _ in range(3):
                x = evolve((x << 16) | word(0), 8) & 65535
            assert x == MODE[q]
        for i in range(16):
            delay = (0x1081326354857687 >> (4*i)) & 15
            old = (0x9BAF >> i) & 1
            control = q ^ ((0xA789 >> i) & 1)
            assert 16-i <= 2*(delay+1) <= 31-i
            x = evolve((MODE[q] << 16) | word(0), delay)
            assert (x >> i) & 1 == old
            assert bool((x >> (i+1)) & 3) == control
            assert (evolve(x, 1) >> i) & 1 == old ^ control

    assert packed(TAG) == 476
    sample = (key() << 48) | 0xDBA13D6BA7B3
    marks = sum(128 << (8*i) for i in range(542))
    for r in range(8):
        candidates = marks
        for i, bit in enumerate(TAG):
            cells = evolve(sample, r+i) << (r+i)
            candidates &= cells if bit == "1" else ~cells
        assert candidates == (1 << 4335 if r == 7 else 0)


def minimum(b, n):
    """Smaller delay for a direct replay, without fixing the exterior phases."""
    _natural(b, n)
    return 509*(len(digits(b))+505*n+1)+514


def budget(b, n):
    """Lean's default delay, aligning both periodic exterior phases."""
    _natural(b, n)
    return 51308*((len(digits(b))+505*n+1)//100+1)


def finish(d):
    return 8*d+202


@cache
def _toggle():
    """The low bit after eight ticks with zero at the unknown cell."""
    return bytes(evolve(x << 1, 8) & 1 for x in range(65536))


@cache
def _left(b, n):
    """Pull the infinite operand back in sixteen-bit blocks.

    At inverse step r the background at depth i is block(i+r).
    Once the context matches beyond the old patch, the rest matches
    by the recurrence for block. Only the finite changes are stored.
    """
    count = 505*n+1
    changes = patch(b)
    offsets = _toggle()
    w = len(digits(b))
    for r in range(1, count+1):
        x = edge((195+8*(count-r)) % 101)
        pulled = []
        for i in range(BLOCKS+CYCLE*(w+r)-r):
            if i >= len(changes) and x == block(i+r-1):
                break
            target = changes[i] if i < len(changes) else block(i+r-1)
            for j in range(15, -1, -1):
                bit = offsets[x] ^ ((target >> j) & 1)
                x = ((x << 1) & 65535) | bit
            pulled.append(x)
        changes = pulled

    # Run the seven-tick phase correction. The first untouched block
    # can still see an edited neighbor, so keep it in the finite patch.
    width = max(len(changes)+1, PRE+1)
    x = edge(195 % 101)
    body, left = [], []
    for i in range(width+CYCLE):
        z = changes[i] if i < len(changes) else block(i+count)
        bits = f"{evolve((x << 16) | z, 7) & 65535:016b}"
        (body if i < width else left).append(bits)
        x = z
    return "".join(body)[::-1], "".join(left)


def source(b, n, m, d=None):
    """Exact finite input of Wave.source, with both exterior periods."""
    Panel(b, n, m)
    if d is None:
        d = budget(b, n)
    _natural(d)
    if d < minimum(b, n):
        raise ValueError("insufficient delay for the first-tag guarantee")
    body, left = _left(b, n)
    right = stock(200+11*1928, 3+3636*m+101)
    assert right[0] == "0" and right[-102] == "1"
    data = body+"1"+right[1:-102]+"0"
    return Row(data, 200+8*d-8080*n-len(body), left, right[-101:])


def trace(row, ticks, *, edit=None):
    """Observe physical site zero from the initial row through ticks inclusive."""
    _natural(ticks)
    x = packed(cone(row, -ticks, ticks+1))
    if edit is not None:
        if row[edit] != 1:
            raise ValueError("expected to clear a high marker")
        if -ticks <= edit <= ticks:
            x ^= 1 << (ticks+edit)
    result = bytearray()
    for offset in reversed(range(ticks+1)):
        result.append(48+((x >> offset) & 1))
        x ^= (x >> 1) | (x >> 2)
    return result.decode()


def first(bits):
    """Return (tick, bit) for the first complete reply, or None."""
    i = bits.find(TAG)
    if i < 0 or i+len(TAG) == len(bits):
        return None
    return i+len(TAG), int(bits[i+len(TAG)])


def replay(b, n, m, d=None, *, shorten=False):
    if d is None:
        d = minimum(b, n)
    row = source(b, n, m, d)
    if shorten and m == n:
        raise ValueError("an early marker requires a later endpoint")
    edit = slot(n, n)+8*d if shorten else None
    return trace(row, finish(d), edit=edit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("--shorten", action="store_true")
    args = parser.parse_args()
    certificates()
    # The quadratic direct replay is intended for n=0.
    print(first(replay(args.b, 0, args.m, shorten=args.shorten)))
