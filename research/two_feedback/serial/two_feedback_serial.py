"""A disjoint signed-literal tape for an unbounded five-state command stream.

Negative sites are counted outwards from the register, so bit j of the
strings returned by clock() and tape() is the cell at physical site -1-j.
No input values enter the clock, addresses or isolated masks.
"""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.general.branches.branch import INVERSE_EXE, restore
from research.compass.four_signed.compass_four_signed import inverse
from research.general.recurrent.recurrent import LEFT, _evolve
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.general.zero.zero_test import INVERSE


def _head():
    x = SLOTS[0][0]
    bits = f"{x:019b}"
    for _ in range(873-19):
        bit = (_evolve(x << 1, 13) ^ (x >> 18)) & 1
        x = ((x << 1) | bit) & ((1 << 26)-1)
        bits += str(bit)
    return bits


HEAD = _head()
RING = LEFT[693:]+LEFT[:693]


def clock(d):
    """Prefix of the rotation-only background."""
    if d < 0:
        raise ValueError("negative depth")
    turns, tail = divmod(max(0, d-873), len(RING))
    return HEAD[:d]+RING*turns+RING[:tail]


def next_slot(p):
    """Consume one command, then an identity run of five-cycle commands."""
    if p < 0:
        raise ValueError("negative position")
    if p == 0:
        return 6
    first = p+1+5*((939+654*(p+1)+284)//285)
    for j in range(13):
        q = first+5*j
        if RING[(57*q-873) % len(RING)] == "0":
            return q
    raise AssertionError("rotation phase certificate failed")


def position(k, advance=next_slot):
    """Dense slot number for the kth independent command, starting at zero."""
    if k < 0:
        raise ValueError("negative command")
    p = 0
    for _ in range(k):
        p = advance(p)
    return p


def address(k, advance=next_slot):
    return -1-57*position(k, advance)


def _border(p, base):
    # Two cells just right of the inverse window. At each 13-tick
    # boundary they come from the rotation profile shifted by 19 cells.
    for j in range(57*p, 0, -19):
        z = int(base[max(0, j-26):j], 2)
        for _ in range(13):
            yield z & 3
            z ^= (z >> 1) | (z >> 2)


@lru_cache(maxsize=16)
def impulse(p, width, backend="auto"):
    """XOR mask of a single isolated transposition after p rotations.

    The returned string starts at site -1-57*p and extends leftwards.
    An inverse with the known right border saves the large blank part
    of the scan when only a short prefix of the band is requested.
    """
    if p < 0 or width < 1:
        raise ValueError("invalid band")
    d = 57*p+width
    base = clock(d)
    if width <= 256 or backend == "python" or (
            backend == "auto" and not INVERSE_EXE.is_file()):
        target = clock(width)[::-1]
        altered = restore(39*p, target[:-1]+"1", tuple(_border(p, base)))[::-1]
    else:
        out = _evolve(int(base, 2), 39*p) ^ (1 << (width-1))
        altered = inverse(39*p, f"{out:0{d}b}"[::-1], backend)[::-1][-width:]
    diff = int(altered, 2) ^ int(base[-width:], 2)
    return f"{diff:0{width}b}"


def _reach(p, width):
    """Last changed offset seen at any intermediate inverse slot."""
    base = clock(57*p+width)
    target = int(base[:width], 2) ^ (1 << (width-1))
    data = bytearray(target.to_bytes(width//8, "big"))
    reach = 1
    for tick, pair in enumerate(reversed(tuple(_border(p, base))), 1):
        for j, byte in enumerate(data):
            data[j] = INVERSE[(pair << 8)+byte]
            pair = data[j] & 3
        if tick % 39 == 0:
            a = 57*(tick//39)
            diff = int.from_bytes(data, "big") ^ int(base[a:a+width], 2)
            reach = max(reach, width+1-(diff & -diff).bit_length())
    return reach


@lru_cache(maxsize=64)
def adaptive(p):
    """Experimental tighter schedule using a moving equality check.

    The Lean schedule uses next_slot. This separate scan checks 78
    consecutive unaffected cells before every 39-tick inverse step.
    """
    if p < 0:
        raise ValueError("negative position")
    if not p:
        return 6
    width = 8*((270*p+512)//8)
    while (reach := _reach(p, width))+78 > width:
        width *= 2
    q = p+1+5*((reach+78-57+284)//285)
    while clock(57*q+1)[-1] != "0":
        q += 5
    return q


def tape(source, depth, backend="auto", advance=next_slot):
    """Query one source bit per visible band, each independently."""
    if depth < 0:
        raise ValueError("negative depth")
    p = k = 0
    out = []
    base = clock(depth)
    while 57*p < depth:
        if depth <= 57*(p+1):
            q = p+1
        else:
            q = advance(p)
        region = base[57*p:57*q]
        bit = source(k)
        if bit not in (0, 1):
            raise ValueError("expected binary source")
        if bit:
            width = len(region)
            bits = int(region, 2) ^ int(impulse(p, width, backend), 2)
            region = f"{bits:0{width}b}"
        out.append(region)
        p, k = q, k+1
    return "".join(out)


class Visit(NamedTuple):
    index: int
    tick: int
    origin: int
    input_site: int
    command: int
    before: int
    after: int


def replay(source, count, s=2, backend="auto", advance=next_slot):
    """Follow one initial cone, including every intervening idle slot."""
    if count < 0 or s not in range(5):
        raise ValueError("invalid visit count or state")
    if count == 0:
        return
    n = position(count-1, advance)+1
    d = 57*n
    initial = tape(source, d, backend, advance)
    z = (PACKETS[s] << d) | int(initial, 2)
    k = p = 0
    for j in range(n):
        pos = d-57*j
        before = PACKETS.index((z >> pos) & 255)
        bit = (z >> (pos-1)) & 1
        z = _evolve(z, 39)
        after = PACKETS.index((z >> (pos-57)) & 255)
        if j == p:
            yield Visit(k, 39*p, -18*p, -1-57*p, bit, before, after)
            k, p = k+1, advance(p) if k+1 < count else n
        elif bit:
            raise AssertionError(f"unexpected active instruction at slot {j}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="first input bits, in chronological order")
    parser.add_argument("--state", type=int, default=2)
    parser.add_argument("--adaptive", action="store_true")
    args = parser.parse_args()
    bits = tuple(map(int, args.word))
    schedule = adaptive if args.adaptive else next_slot
    for item in replay(bits.__getitem__, len(bits), args.state, advance=schedule):
        print(item)
