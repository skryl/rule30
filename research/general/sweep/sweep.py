"""Replay moving Rule 30 readers encountering a growing sequence of delimiters."""

import argparse
from dataclasses import dataclass

from research.general.packets.relay import evolve, packed


@dataclass(frozen=True)
class Strip:
    """Exact sites y in [-width, 4], physical x = t + y.

    In this frame a cell reads y, y+1, y+2 only. Two guard cells from
    the unperturbed period-eight right tail therefore suffice at each tick.
    """

    width: int = 128

    def __post_init__(self):
        if self.width < 12 or self.width % 4:
            raise ValueError("strip width must be at least 12 and a multiple of four")
        bg = packed("1110" * (self.width // 4 + 6))
        mask = (1 << (self.width + 5)) - 1
        guards = tuple(evolve(bg, t) & (mask << 2) & ~mask for t in range(8))
        object.__setattr__(self, "guards", guards)
        object.__setattr__(self, "mask", mask)
        object.__setattr__(self, "bg", bg & mask)

    def initial(self, active=True):
        return self.bg ^ (int(active) << self.width)

    def advance(self, x, t, delta):
        for u in range(t, t + delta):
            z = x | self.guards[u % 8]
            x = (z ^ ((z >> 1) | (z >> 2))) & self.mask
        return x

    def tick(self, x, t, count):
        for u in range(t, t + count):
            yield x
            x = self.advance(x, u, 1)

    def sample(self, x, first, size):
        if first < -self.width or first + size > 5:
            raise ValueError("increase --width to include the requested interval")
        value = (x >> (self.width + first)) & ((1 << size) - 1)
        return format(value, f"0{size}b")[::-1]


@dataclass(frozen=True)
class Pulse:
    n: int
    distance: int
    incoming: str
    output: str
    corrected: str | None
    corrected_output: str | None

    @property
    def launch(self):
        return 8 << self.n

    @property
    def turns(self):
        return (self.distance - 1) // 6

    @property
    def digit(self):
        return 6 * (self.turns + 1) - self.distance

    @property
    def phase(self):
        return 2 * ((-self.distance - 2) % 4)

    @property
    def stop(self):
        return self.launch + 4 * self.turns

    @property
    def source(self):
        return self.launch + self.phase + 4 if self.distance >= 23 else None

    @property
    def lane(self):
        return -self.distance + 12 * ((self.distance - 23) // 12) + 6 if self.distance >= 23 else None


def observe(strip, n, x):
    """Verify one launch, all earlier words, and both causal diagnostics."""
    p = 8 << n
    changes = x ^ strip.initial()
    if not changes:
        raise ValueError("increase --width to reach the next delimiter")
    j = changes.bit_length() - 1 - strip.width
    d = -j
    k = (d - 1) // 6
    q = 6 * (k + 1) - d
    r = 2 * ((j - 2) % 4)
    assert 0 <= q < 6 and 0 <= 4 * k < p and n + 4 <= d <= 3 * p // 2
    turns = list(strip.tick(x, p, 4 * (k + 1) + 1))
    for u in range(k + 1):
        incoming = strip.sample(turns[4 * u], -6 * (u + 1), 11)
        assert incoming[6:] == ("01101" if u % 2 == 0 else "01100")
        if u < k:
            assert incoming[:6] == "101110"
    assert incoming[q] != "101110"[q] and incoming[q + 1:6] == "101110"[q + 1:]
    output = strip.sample(turns[-1], -6 * (k + 1), 5)
    if q == 0:
        assert incoming[:6] == "001110" and output == ("11100" if k % 2 == 0 else "11101")
    corrected = corrected_output = None
    if d >= 23:
        assert r + 4 < 4 * k
        assert strip.sample(turns[r], j, 11) == "00111011101"
        assert strip.sample(turns[r + 4], j, 5) == "01101"
        altered = turns[r + 4] ^ (1 << (strip.width + j))
        z = strip.advance(altered, p + r + 4, 4 * k - r - 4)
        corrected = strip.sample(z, -6 * (k + 1), 11)
        corrected_output = strip.sample(strip.advance(z, p + 4 * k, 4), -6 * (k + 1), 5)
        assert corrected[q:] == "101110"[q:] + incoming[6:]
        if q == 0:
            assert corrected_output == "0" + output[1:]
        m = (d - 23) // 12
        lane = j + 12 * m + 6
        assert -28 <= lane <= -17
        for u in range(2 * m + 1):
            pos = lane - 6 * (u + 1)
            word = strip.sample(turns[r + 4 * u], pos, 11)
            assert word == ("00111011101" if u == 2 * m else "10111011101")
        for v in range(1, m + 1):
            z = strip.advance(altered, p + r + 4, 8 * v - 4)
            assert strip.sample(z, j, 11) == "10111011101"
            assert strip.sample(strip.advance(z, p + r + 8 * v, 4), j, 5) == "11101"
            assert strip.sample(turns[r + 8 * v], j, 11) == "00111011101"
            assert strip.sample(turns[r + 8 * v + 4], j, 5) == "01101"
    return Pulse(n, d, incoming, output, corrected, corrected_output)


def replay(last=17, width=128):
    """Launch the receiver at 8, 16, ..., 8 * 2**last on one unedited orbit."""
    strip = Strip(width)
    t, x, distance = 0, strip.initial(), 0
    for n in range(last + 1):
        p = 8 << n
        x = strip.advance(x, t, p - t)
        t = p
        row = observe(strip, n, x)
        assert distance < row.distance
        distance = row.distance
        yield row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=17, help="largest launch index, costs 8 * 2**last ticks")
    parser.add_argument("--width", type=int, default=128, help="cells left of y=0, multiple of four")
    args = parser.parse_args()
    if args.last < 0:
        parser.error("--last must be nonnegative")
    print(" n   launch   D  k  q  word  input  next   after flip    next")
    for sample in replay(args.last, args.width):
        print(f"{sample.n:2} {sample.launch:8} {sample.distance:3} {sample.turns:2} {sample.digit:2}"
              f"  {sample.incoming[:6]} {sample.incoming[6:]}  {sample.output}"
              f"  {sample.corrected or '-':11}   {sample.corrected_output or '-'}")
