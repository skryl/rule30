"""Two independent debits on each physical digit, followed by a second bank."""
import argparse
from typing import NamedTuple

from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import codes, compile_map


FLAGS = (3, 4, 0, 1)
HEAD = (62380, 264865)
TAIL = (494135, 140453)


def _encode(q, c):
    return FLAGS[2*q+c]


def _decode(s):
    return int(s <= 1), int(s in (1, 4))


def _map(f):
    return tuple(codes(compile_map(tuple(f(s) for s in range(5)))))


def _route(s):
    q, c = _decode(s)
    return _encode(1-q, (1-q)*(1-c))


DIGIT = (
    (HEAD[0], TAIL[0]) + _map(lambda s: _encode(s <= 1, s in (0, 4))),
    (HEAD[1], TAIL[1]) + _map(lambda s: _encode(0, s == 3)),
)
ROUTE = _map(_route)
BELL = _map(lambda s: 0 if any(_decode(s)) else 1)


def _width(a, k):
    if not isinstance(a, int) or a < 0:
        raise ValueError("expected a natural amount")
    if k is None:
        return max(1, a.bit_length())
    if not isinstance(k, int) or k < a.bit_length():
        raise ValueError("amount does not fit the bank")
    return k


def tape(a, k):
    return tuple(op for i in range(_width(a, k)) for op in DIGIT[a >> i & 1])


class Bank(NamedTuple):
    tick: int
    site: int
    requests: tuple
    opening: int
    first: int
    stored: int
    second: int
    terminal: tuple

    @property
    def natural(self):
        return 0 if any(self.terminal) else self.second


class Station(NamedTuple):
    row: Row
    site: int
    date: int


class Trace(NamedTuple):
    x: Bank
    y: Bank
    hits: tuple
    date: int


class _Cone:
    """Bit index j tracks a fixed right-moving ray."""

    def __init__(self, raw, packet_index, origin, monitor=False):
        self.raw = raw
        self.j = packet_index
        self.origin = origin
        self.monitor = monitor
        self.t = 0
        self.hits = []

    def read(self, offset, width=1):
        if self.j+offset < 0:
            raise AssertionError("read outside the moving cone")
        return self.raw >> (self.j+offset) & ((1 << width)-1)

    def evolve(self, n):
        for _ in range(n):
            if self.monitor:
                if self.raw >> (-64-self.origin-self.t) & ((1 << 137)-1) == DETECTOR:
                    self.hits.append(self.t)
            self.raw ^= self.raw >> 1 | self.raw >> 2
            self.t += 1

    def packet(self):
        s = PACKETS.index(self.read(0, 8))
        if s == 2:
            raise AssertionError("unused packet at a borrow boundary")
        return _decode(s)

    def bank(self, k, edit):
        if edit is not None and (not isinstance(edit, int) or edit not in range(k)):
            raise ValueError("the edit must name a digit in the bank")
        tick, site = self.t, self.t+self.j+self.origin
        request = q, c = self.packet()
        opening = first = stored = second = 0
        for i in range(k):
            d = self.read(-1)
            if self.read(-19, 19) != HEAD[d]:
                raise AssertionError(("bad digit command", i))
            opening |= d << i
            self.evolve(3)
            if self.read(-1, 3) != (d ^ q) + 4*c:
                raise AssertionError(("bad middle word", i))
            first |= self.read(-1) << i
            if edit == i:
                self.raw ^= 1 << (self.j-1)
            u = self.read(-1)
            stored |= u << i
            self.evolve(1)
            if self.read(-1) != u ^ c:
                raise AssertionError(("bad second result", i))
            second |= self.read(-1) << i
            self.evolve(152)
            self.j -= 228
            out = self.packet()
            if out != (q*(1-d), c*(1-u)):
                raise AssertionError(("bad borrow", i))
            q, c = out
        if first+request[0] != opening+(q << k) or second+request[1] != stored+(c << k):
            raise AssertionError("failed two-debit balance")
        return Bank(tick, site, request, opening, first, stored, second, (q, c))


def bank(a, k, q=1, c=1, *, edit=None, upper=0, backend="auto"):
    """Standalone register with arbitrary enables and eastern continuation."""
    if (not isinstance(q, int) or not isinstance(c, int) or q not in (0, 1)
            or c not in (0, 1) or not isinstance(upper, int) or upper < 0):
        raise ValueError("expected two bits and a nonnegative upper word")
    k = _width(a, k)
    ops = tape(a, k)
    j = 19*len(ops)
    data = fast(ops, 0, 1, backend)[-j:]
    raw = int(data[::-1] or "0", 2) | ((PACKETS[_encode(q, c)]+(upper << 8)) << j)
    return _Cone(raw, j, -j).bank(k, edit)


def install(a, b, *, k=None, l=None, backend="auto"):
    """Install a stationary detector with a checked compact quiet strip."""
    k, l = _width(a, k), _width(b, l)
    if not k:
        raise ValueError("the first bank needs a positive width")
    ops = tape(a, k)+ROUTE+tape(b, l)+BELL+SEAL+(280326,)*41
    n = len(ops)
    d = 8*((7*n+47)//48)
    while True:
        raw = compact(ops, d, 1, backend)
        if raw is not None:
            size = n+d
            row = Row(raw+f"{PACKETS[_encode(1, 1)]:08b}"[::-1], -66*size, "10")
            return Station(row, 6*size, 13*size+4)
        if d == 2048*n:
            raise AssertionError("uniform guard failed")
        d = min(2048*n, 2*d)


def replay(a, b, *, k=None, l=None, edit=None, backend="auto"):
    """Check both banks and all ticks through the terminal exclusion window."""
    k, l = _width(a, k), _width(b, l)
    row, site, date = install(a, b, k=k, l=l, backend=backend)
    horizon = date+23
    lo = -64-horizon
    raw = int(cone(row, lo, horizon+73)[::-1], 2)
    run = _Cone(raw, site-lo, lo, True)
    x = run.bank(k, edit)
    run.evolve(130)
    run.j -= 190
    y = run.bank(l, None)
    if x.opening != a or y.opening != b:
        raise AssertionError("wrong opening register")
    if y.requests != _decode(_route(_encode(*x.terminal))):
        raise AssertionError("invalid routing")
    run.evolve(horizon-run.t+1)
    return Trace(x, y, tuple(run.hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--k", type=int)
    parser.add_argument("--l", type=int)
    parser.add_argument("--edit", type=int, help="flip source digit i after its first write")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        r = replay(**vars(args))
        print("X", r.x)
        print("Y", r.y)
        print("Detector date", r.date, "hits", r.hits)
    except ValueError as exc:
        parser.error(str(exc))
