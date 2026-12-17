"""Delayed conditional subtraction and a controlled write to a second register."""

from dataclasses import dataclass
from functools import cache

from research.transit.sense.transit_sense import advance, source
from research.transit.west.transit_west import bits, check


def read(row: int, taps: tuple[int, ...]) -> int:
    return sum((row >> j & 1) << i for i, j in enumerate(taps))


@dataclass(frozen=True)
class Register:
    depth: tuple[int, ...]  # Distance to the left of the marker, not a site index.
    phases: tuple[int, ...]
    words: tuple[int, ...]

    def choose(self, n: int, w: int) -> int:
        if not 0 <= w < len(self.phases):
            raise ValueError("word outside register")
        return (self.phases[w]-n) % len(self.phases)

    def sites(self, marker: int) -> tuple[int, ...]:
        return tuple(marker-d for d in self.depth)


@cache
def register(m: int) -> Register:
    if not 1 <= m <= 16:
        raise ValueError("this finite replay supports 1..16 digits")
    src = source(m-1)
    depth = tuple(-j for j in src.rays)
    words = tuple(read(row, tuple(depth[-1]-d for d in depth)) for row in src.phases)
    phases = [-1] * len(words)
    for k, w in enumerate(words):
        phases[w] = k
    if -1 in phases:
        raise RuntimeError("phase map is incomplete")
    return Register(depth, tuple(phases), words)


def packet(n: int, mode: bool, payload: int, tail: int) -> int:
    """Locations relative to the marker at zero."""
    if n < 4 or n % 2 or payload not in (0, 1) or tail < 0:
        raise ValueError("need even n >= 4, a binary operand and a finite suffix")
    op = (3 | (payload << 2)) if mode else (14 if payload else 1)
    return (op | (tail << 4)) << (2*n-1)


def crossing(depth: int) -> int:
    return 1 + depth//2


def alarm(triple: int) -> bool:
    return triple not in (0b100, 0b011)


@cache
def reference(m: int, n: int, i: int, phase: int) -> int:
    """Only the sparse readings matter for the inverse. A short cone suffices."""
    reg = register(m)
    j = reg.depth[-1]
    x = source(m-1).phases[phase] | (packet(n, False, 0, 0) << j)
    return read(advance(x, n+crossing(reg.depth[i])), reg.sites(j))


def recover(m: int, n: int, i: int, high: int) -> int:
    """Restore the unconsumed part from those cells and the detected index."""
    reg = register(m)
    phase = reg.choose(n, 1 << i) % (2 << i)
    for j in range(i+1, m):
        if (reference(m, n, i, phase) ^ high) >> j & 1:
            phase |= 1 << j
    return reg.words[(n+phase) % (1 << m)]


@dataclass(frozen=True)
class Trial:
    seed: int
    marker: int
    queries: tuple[tuple[int, int, int, int], ...]
    value: int
    hit: int | None

    def replay(self, backend: str = "auto") -> str:
        width = max(pos+size+2*t for t, pos, size, _ in self.queries)
        return check(bits(self.seed, width), self.queries, backend)


def pulse(m: int, n: int, word: int, payload: int, tail: int = 0) -> Trial:
    reg = register(m)
    k = reg.choose(n, word)
    marker = max(reg.depth[-1]+3, 2*k)
    taps = reg.sites(marker)
    x = advance(1 << marker, k) | (packet(n, False, payload, tail) << marker)
    qs = [(t, marker, 1, 1) for t in range(n)]
    start = advance(x, n)
    if read(start, taps) != word:
        raise RuntimeError("failed to load word")
    qs.extend((n, j, 1, word >> i & 1) for i, j in enumerate(taps))
    qs.append((n, marker, 4, (payload << 1) | 8))
    # Compare the two outputs to the third cell at every crossing.
    y = start
    output = 0
    flags = 0
    hit = None
    for s in range(1, crossing(reg.depth[-1])+1):
        y = advance(y, 1)
        p = marker+1-2*s
        triple = y >> p & 7
        qs.append((n+s, p, 3, triple))
        if hit is None and alarm(triple):
            hit = s
        for i, j in enumerate(taps):
            if p <= j < p+2:
                z = y >> j & 1
                output |= z << i
                flags |= int(z == triple >> 2) << i
    if flags:
        i = (flags & -flags).bit_length()-1
        if hit != crossing(reg.depth[i]):
            raise RuntimeError("misplaced first crossing")
        arrived = advance(start, hit)
        qs.extend((n+hit, j, 1, arrived >> j & 1) for j in taps[i+1:])
        high = recover(m, n, i, read(arrived, taps))
        mask = (2 << i)-1
        output = (output & mask) | (high & ~mask)
    if output != (word-payload) % (1 << m):
        raise RuntimeError("incorrect conditional subtract")
    # The first two updates also implement the separate low-address gate.
    if m >= 3:
        expected = word ^ ((1-payload) | payload << 1 | (int(word & 3 == 3) << 2))
        qs.extend((n+2, j, 1, expected >> i & 1) for i, j in enumerate(taps[:3]))
    return Trial(x, marker, tuple(qs), output, hit)


def circuit(i: int, n: int, old: int, m: int, w: int, payload: int, tail: int = 0) -> Trial:
    """Write at tap i and control the next operation on a literal m-bit word."""
    if m < 2 or not 0 <= w < 1 << m:
        raise ValueError("supply at least two data cells")
    reg = register(i+1)
    k = reg.choose(n, old << i)
    depth = reg.depth[i]
    marker = max(2*k, depth+m)
    j = marker-depth
    mode = depth % 2 == 0
    t = n+crossing(depth)
    base = advance(1 << marker, k)
    ref = packet(n, mode, 0, 0) << marker
    # Choose raw inputs from right to left, independent of the payload.
    for h in range(m):
        pos = j-1-h
        if (advance(base | ref, t) >> pos ^ w >> h) & 1:
            base ^= 1 << pos
    x = base | (packet(n, mode, payload, tail) << marker)
    v = old ^ payload
    qr = [(n, j, 1, old), (t, j, 1, v), (t, j+1, 1, int(payload or mode))]
    if t >= n+2:
        qr.append((t, j+2, 1, 1-payload))
    qr.extend((t, j-1-h, 1, w >> h & 1) for h in range(m))
    next_low = (w & 1) ^ (v | payload | int(mode))
    next_high = (w >> 1 & 1) ^ (v | (w & 1))
    qr.append((t+1, j-2, 2, 2*next_low+next_high))
    return Trial(x, marker, tuple(qr), v, t)


def demo(backend: str = "auto") -> None:
    for word in (0x35A, 0x880, 0x800, 0):
        for b in range(2):
            a = pulse(12, 32, word, b, 0x81A)
            name = a.replay(backend)
            signal = f"first hit after {a.hit} ticks" if a.hit else "no hit in the tested word"
            print(f"{word:03x} - {b} -> {a.value:03x}, {signal}")
    for i in range(12):
        for b in range(2):
            circuit(i, 32, i % 2, 20, 0x93D7A, b, 0xAE).replay(backend)
    print("Verified", name)


if __name__ == "__main__":
    demo()
