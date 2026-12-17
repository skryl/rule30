"""Exact Bars source replay, installation arithmetic and timing decoder.

The moving raw Queue, long inverse installation and infinite pulse claims
are Lean proofs. The reduced physical check uses a short upper sender.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product

from research.watch_head_canal.offset.watch_head_canal_offset import Bits, PERIOD, entry, first_mark, raw, reduced
from research.watch_head_canal.octet.watch_head_canal_octet import APPEND, D, DOWN, U
from research.watch_head_canal.square.watch_head_canal_square import Z, controls, source


def bars(xs: Bits) -> Bits:
    """Emit two literal variable writers around repeated D writers."""
    if set(xs)-{0, 1}:
        raise ValueError("Expected binary timing flags.")
    return tuple(bit for x in xs for bit in (((U if x else Z[0])+D)*2))


def budget(n: int, b: int) -> int:
    length = 56*b+14*(23*(n+1)**3+2)
    k = length+7*length*(1+length.bit_length())+3
    return (PERIOD << (24*k+3*length))+PERIOD*10373+n+2


@dataclass(frozen=True, repr=False)
class Schedule:
    command: int
    payload: Bits
    contact: int
    stamp: int
    point: int
    correction: int


def plan(n: int, xs: Bits) -> Schedule:
    """Apply the exact reference formulas without running the offered input."""
    b, h = len(xs), sum(xs)
    w = raw(n)
    q = source(w, positive=True)
    k, payload = first_mark(w)
    assert q.mark == k
    command = k+56*b+14*b*(q.halvings+2)+14*h
    payload = payload[:4]+DOWN*(2*b)+payload[4:]
    origin = bars(xs)+w
    epoch = (entry(payload) << (3*command))-entry(origin)
    correction = 11*((600*epoch) % 943)
    t = PERIOD*epoch
    prep = t+PERIOD*correction
    B = budget(n, b)
    K = 2*B-prep//943
    assert prep % 943 == 0 and prep+n+2 <= B <= K
    point = 264+943*K+prep
    assert point == 264+1886*B
    stamp = 1881*K+523-PERIOD*correction
    return Schedule(command, payload, t, stamp, point, correction)


def decode(n: int, b: int, stamp: int) -> Bits:
    """Invert a valid first loss by arithmetic, without a phase scan."""
    if not b:
        return ()
    scaled = (943*(3762*budget(n, b)+523-stamp))//PERIOD
    # scaled = 1881*epoch + 2824*correction.
    # Every bar word begins with seven zeros. Thus -epoch mod 2^21
    # is the known launch rank of those zeros.
    residue = (scaled+1881*entry((0,)*7)) % (1 << 21)
    correction = ((residue//8)*pow(353, -1, 1 << 18)) % (1 << 18)
    epoch = (scaled-2824*correction)//1881
    digits = (-epoch-1) % (1 << (168*b))
    return tuple((digits >> (168*i+22)) & 1 for i in range(b))


def negative(w: Bits, b: int) -> int:
    """Replay to a repeated nonempty state, allowing persistent D pairs."""
    q = deque(w)
    seen = {}
    for k in range(32*len(w)):
        assert q
        if len(q) < 100+14*b:
            key = k % 14, tuple(q)
            if key in seen:
                return k-seen[key]
            seen[key] = k
        if q.popleft():
            assert k % 14 != 3
            q.extend(APPEND.get(k % 14, ()))
    raise AssertionError("No small recurring state in this verification run.")


def verify(n: int, b: int) -> None:
    """Compare every flag pattern with independent source execution."""
    contacts, stamps, commands, points = set(), set(), set(), set()
    for xs in product((0, 1), repeat=b):
        a = plan(n, xs)
        v = bars(xs)+raw(n)
        assert (a.command, a.payload) == first_mark(v)
        assert decode(n, b, a.stamp) == xs
        for i in range(n):
            for z in (0, 1):
                assert negative(bars(xs)+raw(n, i, z), b) > 0
        for i in range(n+1):
            assert negative(bars(xs)+raw(n, i if i < n else None, opened=True), b) > 0
        contacts.add(a.contact)
        stamps.add(a.stamp)
        commands.add(a.command)
        points.add(a.point)
    assert len(contacts) == len(stamps) == 1 << b
    assert len(commands) == b+1 and len(points) == 1


if __name__ == "__main__":
    n, b = 1, 2
    verify(n, b)
    for flags in product((0, 1), repeat=b):
        a = plan(n, flags)
        print(flags, "mark", a.command, "correction", a.correction,
              "date bits", a.contact.bit_length(), a.stamp.bit_length(),
              "decoded", decode(n, b, a.stamp))
    for fault in (None, 0):
        checks = controls(n, raw(n, fault), 1)
        print("Reduced, fault", fault, [reduced(checks, t) for t in (0, 11)])
