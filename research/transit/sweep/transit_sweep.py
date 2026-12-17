"""Two linked signed Toffoli writes on a finite blank-edge seed.

The temporal profiles used to design the seed are independent of the
native replay. Only the finite seed is supplied to Rule 30.
"""

from dataclasses import dataclass
from functools import cache

from research.transit.wake.transit_wake import first_change, wake
from research.transit.west.transit_west import bits, check


def extend(x: int, y: int, z: int) -> int:
    """Form a cyclic 16-tick column from its two left neighbors."""
    for t in range(16):
        z |= ((x ^ (y | z)) >> t & 1) << (t+1)
    return z


@cache
def prefix() -> str:
    """Choose between extensions only where the predecessor stays low."""
    choices = iter((0, 0, 0, 0, 0, 1))
    seed, x, y = bytearray(b"1"), 0, 65535
    while True:
        if y:
            # A high center erases any guess within one cycle.
            bit = extend(x, y, 0) >> 16
        elif x.bit_count() % 2:
            seed.append(48)  # First column requiring a 32-tick period.
            return seed.decode()
        else:
            bit = next(choices)
        seed.append(48 + bit)
        z = extend(x, y, bit)
        if z >> 16 != bit:
            raise RuntimeError("inconsistent temporal profile")
        x, y = y, z & 65535


@dataclass(frozen=True)
class Clock:
    taps: tuple[int, ...]
    rows: tuple[int, ...]

    def read(self, t: int, j: int) -> int:
        return self.rows[t % len(self.rows)] >> j & 1


@cache
def calibrated() -> Clock:
    s = prefix()
    rows = [int(s[::-1], 2)]
    for t in range(32):
        rows.append(wake(rows[-1], t, len(s), False))
    taps = []
    for i in range(5):
        p = 1 << i
        j = first_change(rows[0], rows[p])
        if j is None or j != first_change(rows[p], rows[2*p]):
            raise RuntimeError("failed early-lock certificate")
        taps.append(j)
    if rows[32] != rows[0] or taps[-1]+1 != len(s):
        raise RuntimeError("wrong calibration width")
    return Clock(tuple(taps), tuple(rows[:-1]))


@dataclass(frozen=True)
class Gate:
    start: int
    period: int
    left: int
    middle: int
    right: int
    flight: int
    signs: tuple[int, int, int]

    def apply(self, d: int, b: int, c: int) -> int:
        z, l, r = self.signs
        return c ^ z ^ ((d ^ l) & (b ^ r))

    def code(self, f: int) -> tuple[int, int]:
        """Bit d of f is the wanted result at control d."""
        z, l, r = self.signs
        return ((f ^ (f >> 1)) & 1) ^ r, ((f >> l) & 1) ^ z

    def tick(self, q: int) -> int:
        return self.start + self.period*q

    def word(self, q: int) -> tuple[int, int, int]:
        t = self.tick(q)
        x = calibrated()
        return x.read(t, self.left), x.read(t, self.middle), x.read(t+self.flight, self.right)

    def output(self, q: int) -> int:
        return calibrated().read(self.tick(q)+self.flight+1, self.right)

    def route(self, q: int, nxt: "Gate") -> int:
        return q//4 + (self.output(q % 4) ^ nxt.word(0)[0])


@cache
def gate(n: int) -> Gate:
    c = calibrated()
    if not 0 <= 2*n+2 < len(c.taps):
        raise ValueError("stage outside the finite example")
    j, mid, k = c.taps[2*n:2*n+3]
    flight = (k-j-2)//2
    p = 4**n
    lo = gate(n-1).start+p+gate(n-1).flight+1 if n else 0
    for start in range(lo, lo+p):
        pulses = [c.read(start+p*q+flight, k-2) for q in range(4)]
        if sum(pulses) % 2:
            # One exceptional pair out of the four control combinations.
            z = int(sum(pulses) == 3)
            e = start+p*pulses.index(1-z)
            signs = (z, 1-c.read(e, j), 1-c.read(e, mid))
            return Gate(start, p, j, mid, k, flight, signs)
    raise RuntimeError("no odd-weight launch class")


def program(d: int, f: int, g: int) -> int:
    """A starting launch in 0..31 for a chosen script on the example."""
    u, v = gate(0), gate(1)
    for q in range(32):
        if u.word(q) == (d, *u.code(f)) and v.word(u.route(q, v))[1:] == v.code(g):
            return q
    raise ValueError("only binary controls and two-bit truth tables")


def replay(backend: str = "auto") -> str:
    """Check two stages, recovery, and every three-input gate case."""
    s, c, u, v = prefix(), calibrated(), gate(0), gate(1)
    horizon = v.tick(16)+v.flight+1
    origin = 2*horizon
    seed = "0"*origin+s
    queries = set()
    for t in range(33):
        queries.add((t, origin-2*t, len(s), c.rows[t % 32]))
    for q in range(64):
        r = u.route(q, v)
        if v.word(r)[0] != u.output(q):
            raise RuntimeError("receiver missed the written answer")
        for h, i in ((u, q), (v, r)):
            t = h.tick(i)
            a = t+h.flight
            d, b, old = h.word(i)
            result = h.apply(d, b, old)
            for j, value in ((h.left, d), (h.middle, b)):
                queries.add((t, origin+j-2*t, 1, value))
            queries.add((a, origin+h.right-3-2*a, 4, (old << 3) | (3*(old ^ result))))
            queries.add((a+1, origin+h.right-2*(a+1), 1, result))
    return check(seed, sorted(queries), backend)


def demo(backend: str = "auto") -> None:
    print("Addresses", calibrated().taps)
    u, v = gate(0), gate(1)
    print(u)
    print(v)
    print("start D B C answer write next B C answer write")
    for q in range(8):
        r = u.route(q, v)
        print(u.tick(q), *u.word(q), u.output(q), u.tick(q)+u.flight+1,
              v.tick(r), *v.word(r)[1:], v.output(r), v.tick(r)+v.flight+1)
    print("Verified", replay(backend))


if __name__ == "__main__":
    demo()
