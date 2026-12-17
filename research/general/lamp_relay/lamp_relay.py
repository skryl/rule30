"""A remote gate and two stationary alarms on one free Rule 30 orbit.

Coordinates used to build the row are receiver coordinates. The chosen
readout is then fixed at site 6 or 13 for the whole run, including the
entire transmission. The Lean layout translates that site to zero.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_loop.lamp_loop import require
from research.general.lamp_nand.lamp_nand import evolve
from research.general.lamp_renew.lamp_renew import OVERWRITE, advance
from research.quick.jump.quick_jump import PATCH, Q7, TABLE, column


C = 0x13A7B0
Q = 0x2B0DF
FRONT = (0x21D443, 0x1A52AE3)
PREFIX = (0x3EA, 0x11577)
WIDTH = (10, 19)
ORIGIN = (6, 13)
LITERAL = "10111111011101010111001"
MATCH = int(LITERAL[::-1], 2)
WALL = MATCH & ((1 << 18)-1)
MARGIN = 32


def requests(n):
    if n < 0:
        raise ValueError("negative distance")
    d = 4242 + 70*n
    return [2 * (j % 7 != 6) for j in range(d)] + [
        2 * (C >> j & 1) + (Q >> j & 1) for j in range(21)]


def route(pulse):
    """Track exactly the protected bits for an arbitrary further suffix."""
    z, k = FRONT[pulse], 25
    for j in range(21):
        c = C >> j & 1
        require(c or z & 1 == Q >> j & 1, j, "unmatched boundary")
        require(z & 63 not in (0x2A, 0x37), j, "early frame")
        k -= 1 - (z >> (k-1) & 1)
        z = ((z << 1 | c) ^ (z | z >> 1)) & ((1 << k)-1)
    require(z == PREFIX[pulse] and k == WIDTH[pulse], 21, "handoff")
    return z, k


def tile(width, bits, length):
    return bits * ((1 << (width*((length+width-1)//width))) - 1) // ((1 << width)-1)


@lru_cache(maxsize=8)
def western(n, count):
    """Recover exactly the needed prefix, from site zero going west."""
    length = (count+7)//8
    y = bytearray(sum((column(6+8*j+i) & 1) << i for i in range(8))
                  for j in range(length))
    for state in reversed(requests(n)):
        for j, block in enumerate(y):
            state, y[j] = TABLE[state][block]
    return int(''.join(f'{v:08b}'[::-1] for v in y), 2), 8*length-1


@dataclass(frozen=True)
class Tail:
    """Bits read from site zero going west. The lowest bit is read first."""
    offset: int
    period: int
    prefix: int
    cycle: int

    def first(self, count):
        word = self.prefix | (tile(self.period, self.cycle, max(0, count-self.offset))
                              << self.offset)
        return word & ((1 << count)-1)


def pull(tail, state):
    """Run a two-bit transducer. Five aligned samples force a repeat."""
    if state not in range(4):
        raise ValueError("invalid boundary pair")
    a, p = tail.offset, tail.period
    buf = bytearray(tail.prefix.to_bytes((a+7)//8, "little")[:a//8])
    for j, block in enumerate(buf):
        state, buf[j] = TABLE[state][block]
    y = tail.first(a+4*p) >> (8*len(buf))
    z = 0
    seen = {}
    for j in range(a % 8 + 4*p + 1):
        if j >= a % 8 and (j-a % 8) % p == 0:
            if state in seen:
                break
            seen[state] = j
        z |= (state >> 1) << j
        state = 2*((y & 1) ^ int(state != 0)) + (state >> 1)
        y >>= 1
    else:
        raise ValueError("five distinct two-bit states")
    period = j-seen[state]
    word = int.from_bytes(buf, "little") | (z << (8*len(buf)))
    cut = 8*len(buf) + seen[state]
    # Remove any periodic part still at the end of the prefix.
    offset = ((word ^ (word >> period)) & ((1 << cut)-1)).bit_length()
    return Tail(offset, period, word & ((1 << offset)-1),
                word >> offset & ((1 << period)-1))


def background(n):
    """Build a full finite description, including the infinite western tail."""
    y = Tail(0, 7, 0, 0x77)
    for state in reversed(requests(n)):
        y = pull(y, state)
    return y


def seed(n, g, a, b, suffix, count):
    """Return the physical row, receiver origin and fixed readout position."""
    if not 0 <= g < 16 or a not in (0, 1) or b not in (0, 1) or suffix < 0:
        raise ValueError("invalid gate, operand or suffix")
    d = 4242 + 70*n
    f = min(g, 15-g)
    positive = g == (15-f if f < 6 else f)
    left, origin = western(n, count)
    east = tile(15, Q7, d+26) & ((1 << (d+26))-1)
    east ^= (PATCH[f] ^ (a << 19) ^ (b << 21)) << (915+15*n)
    east |= suffix << (d+26)
    z = left | ((east >> 1) << (origin+1))
    return z, origin, ORIGIN[positive]


def cells(z, start, width):
    return z >> (MARGIN+start) & ((1 << width)-1)


def sensors(z):
    """Both readouts are single-row tests. No date occurs here."""
    low = cells(z, -17, 23) == MATCH
    high = (cells(z, -17, 18) == WALL and cells(z, 1, 4) == 11 and
            bool(OVERWRITE >> cells(z, 5, 8) & 1))
    return low, high


def compare(z, site, ticks):
    """A separate comparison trajectory, starting with one changed site."""
    z ^= 1 << (MARGIN+site)
    for _ in range(ticks):
        z = (z << 1) ^ (z | z >> 1)
    return z


def clocked(z):
    return cells(z, -6, 8) == 0x54


def check_low(rows, t):
    """All slices used for the comparisons have a full causal cone."""
    require(cells(rows[t+7], 0, 3) == 0 and cells(rows[t+8], 1, 2) == 0, t, "low gate")
    require(not clocked(rows[t+9]) and clocked(rows[t+17]), t, "long branch")
    previous, launch = rows[t-8], rows[t]
    require(cells(compare(previous, 1, 15), 0, 3) != 0 and
            clocked(compare(previous, 1, 17)), t, "previous register")
    changed = cells(previous ^ launch, 3, 3)
    require(changed, t, "stale operand")
    for k in range(3):
        if changed >> k & 1:
            require(cells(compare(launch, 3+k, 7), 0, 3) != 0 and
                    clocked(compare(launch, 3+k, 9)), t, "stale substitution")
    other = compare(rows[t+8], 4, 9)
    require(clocked(other) and cells(other, 3, 4) != cells(rows[t+17], 3, 4),
            t, "reuse after recovery")
    return changed


def check_high(rows, t):
    require(cells(rows[t+4], 2, 1) and cells(rows[t+8], 1, 2) == 3 and
            not cells(rows[t+8], 4, 1), t, "overwrite")
    other = compare(rows[t+8], 4, 1)
    require(clocked(other) and clocked(rows[t+9]) and cells(other ^ rows[t+9], 5, 1),
            t, "immediate reuse")


@dataclass(frozen=True)
class Run:
    site: int
    launch: int
    low: tuple
    high: tuple
    changed: tuple


def replay(n=0, g=6, a=1, b=0, suffix=1, rounds=160):
    if rounds < 1:
        raise ValueError("expected a positive number of rounds")
    d = 4242 + 70*n
    launch, stop = d+21, d+21+8*rounds
    z, o, site = seed(n, g, a, b, suffix, stop+MARGIN+18)
    answer = g >> (a+2*b) & 1
    active = site if answer else 19-site
    pulse = int(active == 13)
    rows, low, high = [], [], []
    for t in range(stop+17):
        word = z >> (o+site-MARGIN) & ((1 << (2*MARGIN+1))-1)
        rows.append(word)
        if t == d:
            require(z >> (o+1) & ((1 << 25)-1) == FRONT[pulse], t, "pulse")
        if t == launch:
            require(z >> (o+1) & ((1 << WIDTH[pulse])-1) == PREFIX[pulse], t, "frame")
            x = z >> (o+active+1)
        expected = False, False
        if t >= launch:
            require(x == z >> (o+active+1), t, "whole word")
            require(z >> (o+active) & 1 == int((t-launch) % 8 != 7), t, "clock")
            if answer and (t-launch) % 8 == 0:
                expected = x & 31 == 19, x & 15 == 11 and not advance(x) & 8
            x = evolve(t-launch, x)
        marks = sensors(word)
        require(marks == expected, t, "report mismatch")
        if t < stop:
            if marks[0]:
                low.append(t)
            if marks[1]:
                high.append(t)
        # Drop the westmost site. The eastern tail is exactly zero.
        z ^= (z >> 1) | (z >> 2)
        o -= 1
    changed = tuple(check_low(rows, t) for t in low)
    for t in high:
        check_high(rows, t)
    for hits, bound in ((low, 1208), (high, 1216)):
        if answer:
            edges = [launch-1, *hits, stop]
            require(all(y-x <= bound for x, y in zip(edges, edges[1:])), stop, "missed report")
        else:
            require(not hits, stop, "rejected input fired")
    return Run(site, launch, tuple(low), tuple(high), changed)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--block", type=int, default=0)
    ap.add_argument("--gate", type=int, default=6)
    ap.add_argument("--inputs", type=int, nargs=2, default=(1, 0))
    ap.add_argument("--rounds", type=int, default=160)
    ap.add_argument("--suffix", type=lambda v: int(v, 0), default=1)
    ap.add_argument("--tail", action="store_true")
    ap.add_argument("--all", action="store_true")
    args = ap.parse_args()
    if args.tail:
        y = background(args.block)
        print(f"Western period {y.period} after {y.offset} sites. Cycle {y.cycle:#x}.")
    cases = [(g, j & 1, j >> 1) for g in range(16) for j in range(4)] if args.all else [
        (args.gate, *args.inputs)]
    for g, a, b in cases:
        r = replay(args.block, g, a, b, args.suffix, args.rounds)
        print(f"g={g:2} ab={a}{b} station={r.site} launch={r.launch} "
              f"low={r.low[:4]} high={r.high[:4]}")


if __name__ == "__main__":
    main()
