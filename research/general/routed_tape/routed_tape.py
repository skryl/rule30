"""Compile and replay a pass over independently preloaded pairs."""

import argparse
from functools import lru_cache

from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row
from research.general.target_switch.target_switch import BLOCK, TICKS, WIDTH, packet, run

TERMINAL = 0x13C873
PERIOD = 2961
DOCK = 142
OTHER = 0x20F12971953


def update(state, pair):
    """The two-bit gate, also its own inverse on a destination."""
    u, v = state
    a, b = pair
    return a ^ (u & v & b), b ^ ((1-u) & v)


def decode(state, history):
    """Recover the preloaded pairs using only the sequence of writes."""
    for pair in history:
        yield update(state, pair)
        state = pair


@lru_cache(maxsize=1)
def _background():
    """Left cells of the terminal instruction in order from site -1."""
    window = TERMINAL
    bits = format(window, "021b")
    for _ in range(DOCK+2*PERIOD-len(bits)):
        cell = (evolve(window << 1, 14) ^ (window >> 20)) & 1
        bits += str(cell)
        window = ((window << 1) | cell) & ((1 << 28)-1)
    assert bits[DOCK:DOCK+PERIOD] == bits[DOCK+PERIOD:]
    return bits[:DOCK], bits[DOCK:DOCK+PERIOD]


def ground(size):
    """Bits of the terminal left field, lowest physical site first."""
    dock, ring = _background()
    return (dock + ring*(1+size//PERIOD))[:size][::-1]


@lru_cache(maxsize=64)
def prefix(pairs, size):
    """Invert each 28-tick command to obtain the specified left prefix."""
    count = size-WIDTH*len(pairs)
    if count < 0:
        raise ValueError("too few cells for this tape")
    target = int(ground(count)[::-1] or "0", 2)
    mask = (1 << (2*TICKS))-1
    for a, b in reversed(pairs):
        packet(a, b)
        command = (BLOCK if b else OTHER) ^ (1-a)
        word = command
        for j in reversed(range(count)):
            cell = (evolve((word & mask) << 1, TICKS) ^ (target >> j)) & 1
            word = (word << 1) | cell
        target = word
        count += WIDTH
    return format(target, f"0{size}b")[::-1] if size else ""


def seed(u, v, pairs):
    """Exact finite patch and both tails, with a common left phase."""
    pairs = tuple(pairs)
    size = 206+PERIOD*len(pairs)
    _, ring = _background()
    offset = (size-DOCK) % PERIOD
    left = ring[offset:]+ring[:offset]
    return Row(prefix(pairs, size) + packet(u, v), -size, left, "0")


def window(u, v, pairs, extra=0):
    """Restrict the exact row to the cells used by one packed display."""
    pairs = tuple(pairs)
    if extra < 0:
        raise ValueError("negative number of extra cells")
    size = WIDTH*len(pairs)+extra
    return Row(prefix(pairs, size) + packet(u, v), -size)


def replay(u, v, pairs, flips=None):
    """Never change a cell unless a diagnostic flag was supplied."""
    pairs = tuple(pairs)
    yield from run(window(u, v, pairs), len(pairs), flips)


def pair(text):
    if text not in ("00", "01", "10", "11"):
        raise argparse.ArgumentTypeError("expected a pair such as 01")
    return tuple(map(int, text))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("uv", type=pair, help="receiver and sender")
    parser.add_argument("pairs", nargs="+", type=pair, help="destination pairs")
    parser.add_argument("--at", type=int, default=0, help="zero-based diagnostic round")
    parser.add_argument("--flips", default="0000", help="flip at +1, +2, +3, +28")
    args = parser.parse_args()
    print(" tick  site  input   +1 +2 +3   preload   output")
    try:
        for e in replay(*args.uv, args.pairs, {args.at: args.flips}):
            print(f"{e.tick:5} {e.site:5}  {e.data}   {e.sent}  {e.received}  {e.read}"
                  f"    {e.preload}   {e.output}")
    except ValueError as exc:
        parser.error(str(exc))
