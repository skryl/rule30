#!/usr/bin/env python3
"""An autonomous stationary MUX, a single-output edit and moving carry rays."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.geometric.double_tape_geometric import ENDPOINT, RIGHT_UNIT, initial17, stock58
from research.double_tape.receiver.double_tape_receiver import BASE
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

ANCHOR = 175
HELPERS = f"{302:09b}"[::-1]
PERIOD = 1111


def mount(upper, a=ANCHOR):
    """Place the nine fixed cells at a. Preserve all sites from a+9."""
    left = "".join(str((BASE >> ((55-i) % 143)) & 1) for i in range(143))
    end = max(a+9, upper.start+len(upper.data))
    return Row(HELPERS+cone(upper, a+9, end), a, left,
               cone(upper, end, end+len(upper.right)))


def feeder(n, b, up=0):
    """The signed operand starts on the first two multiplexer inputs."""
    _natural(n, b, up)
    word = initial17(b, up)
    end = ENDPOINT+RIGHT_UNIT*n
    data = f"{word:017b}"[::-1]+stock58(201, end-201)+"0"
    return mount(Row(data, 184, right=stock58(end+1, 101)))


def select(h):
    return h & 1 if h & 2 else (h >> 2) & 1


def phase(h):
    """Intervene on the earlier physical inverse in one low-nibble case."""
    return 4 if h % 16 == 8 else 5


def table():
    """Reconstruct every transition and edit directly, without Lean's masks."""
    edges = [set() for _ in range(32)]
    for u in range(1 << 16):
        # The 36-cell cone starts at a-11 and ends at a+24.
        w = 618976 | (u << 20)
        h, q = u & 31, select(u)
        y = evolve(w, 11)
        assert y & 511 == 302
        edges[h].add((y >> 9) & 31)
        if q == 0:
            t = phase(h)
            z = evolve(w, t) ^ (1 << (24-2*t))
            assert (evolve(z, 5-t) >> 14) & 1
            y = evolve(z, 11-t)
            assert y & 511 == 302 and not select(y >> 9)

    @cache
    def rank(h):
        return 1+max((rank(v) for v in edges[h] if select(h) == select(v)), default=0)

    for h, choices in enumerate(edges):
        assert all(h % 16 != v % 16 for v in choices)
        assert rank(h) <= (2 if select(h) else 6)
    masks = sum(1 << (32*h+v) for h, choices in enumerate(edges) for v in choices)
    ranks = sum(rank(h) << (3*h) for h in range(32))
    return masks, ranks


@dataclass(frozen=True)
class Reading:
    index: int
    pins: str
    value: int

    @property
    def edit(self):
        t = phase(packed(self.pins))
        return 11*self.index+t, 13-t


def observe(x, count, *, a=ANCHOR, begin=0, backend="python"):
    """Read raw cells at four distinct physical phases on one unchanged orbit."""
    _natural(count, begin)
    if not count:
        return []
    windows = []
    for k in range(begin, begin+count):
        t = 11*k
        windows.extend([(t, a, 14), (t+4, a+9, 1), (t+5, a+8, 1), (t+6, a+7, 1)])
    _, fields = sample(x, windows, backend)
    result = []
    for i in range(count):
        word, left, middle, right = fields[4*i:4*i+4]
        pins = word[9:]
        q = select(packed(pins))
        assert word[:9] == HELPERS
        assert (int(left), int(middle), int(right)) == (1-q, q, 1-q)
        if i:
            assert result[-1].pins[:4] != pins[:4]
        result.append(Reading(begin+i, pins, q))
    return result


def feedback(x, k, *, a=ANCHOR, backend="python"):
    """Check 01 becomes 10 with one output edit, and by restoring two inputs."""
    rows = observe(x, 9, a=a, begin=k, backend=backend)
    first = next(u for u, v in zip(rows, rows[1:]) if (u.value, v.value) == (0, 1))
    t, offset = first.edit
    start = 11*first.index
    # The sampler reads before flipping. Phase six records the new complement.
    windows = [(start+6, a+7, 1), (start+11, a, 9), (start+16, a+8, 1)]
    edit = t, a+offset
    _, rerun = sample(x, windows, backend, flip=edit)
    assert rerun == ["0", HELPERS, "0"]
    _, words = sample(x, [(start, a-11, 36)], backend)
    w = packed(words[0]) | (3 << 20)
    y = evolve(w, 11)
    assert (evolve(w, 5) >> 14) & 1 and y & 511 == 302 and not select(y >> 9)
    return first, edit


def carry(x, top, k, *, a=ANCHOR):
    """Rightmost difference after 1111 times 2^k, on the feeder's moving rays."""
    _natural(k)
    t = PERIOD << k
    lo = a-t-143
    w = packed(cone(x, lo, top+2*t+1))
    changed = (w ^ evolve(w, t)) & ((1 << (top-lo+1))-1)
    assert changed
    return lo+changed.bit_length()-1


def gap(k):
    """Return an odd dyadic multiplier and the corresponding check spacing."""
    _natural(k)
    base = 101 << k
    m = next(i for i in range(1, 26, 2) if base*i % 13 == 2)
    return m, base*m


@dataclass(frozen=True)
class Comparison:
    digit: int
    rays: tuple[int, ...]
    ticks: tuple[int, int]
    inputs: tuple[str, str]
    outputs: tuple[str, str]
    edit: tuple[int, int]


def compare(n, b, up, k, *, begin=0, backend="python"):
    """Find a live pair on common moving rays and check all lower carry digits."""
    _natural(begin)
    x = feeder(n, b, up)
    _, distance = gap(k)
    later, edit = feedback(x, begin+distance, backend=backend)
    s, t = 11*(later.index-distance), 11*later.index
    rays = tuple(carry(x, ENDPOINT+RIGHT_UNIT*n, i) for i in range(k+1))
    assert all(i > j for i, j in zip(rays, rays[1:]))
    ray = ANCHOR+5-t
    previous = []
    for date in (s, t):
        at = ray+date
        windows = [(date, r+date, 1) for r in rays]+[(date, at, 7), (date+4, at+4, 1)]
        _, values = sample(x, windows, backend)
        previous.append(("".join(values[:-2]), values[-2], values[-1]))
    (d0, p0, f0), (d1, p1, f1) = previous
    assert d0[:-1] == d1[:-1] and d0[-1] != d1[-1]
    assert p0 == "1001110" and p1 == "1001"+later.pins[:3]
    assert (f0, f1) == ("0", "1") and ray <= rays[-1]
    return Comparison(k, rays, (s, t), (p0[4:], p1[4:]), (f0, f1), edit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="geometric countdown")
    parser.add_argument("b", type=int, choices=range(4), help="signed operation input")
    parser.add_argument("--up", action="store_true")
    parser.add_argument("--count", type=int, default=32)
    parser.add_argument("--digit", type=int)
    parser.add_argument("--begin", type=int, default=0)
    args = parser.parse_args()
    x = feeder(args.n, args.b, int(args.up))
    readings = observe(x, args.count, begin=args.begin)
    print("selector outputs", "".join(str(r.value) for r in readings))
    hit, edit = feedback(x, args.begin)
    print("rising pair at check", hit.index, "reversed by one edit at", edit)
    if args.digit is not None:
        print(compare(args.n, args.b, int(args.up), args.digit, begin=args.begin))
