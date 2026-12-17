#!/usr/bin/env python3
"""Transfer one unit from a signed pair into an arbitrary-size physical counter."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import compile_body, word
from research.double_tape.geometric.double_tape_geometric import ENDPOINT, PERIOD, RIGHT_UNIT, initial17, stock58
from research.double_tape.rhythm.double_tape_rhythm import mount
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

HELPER = 3210
LOW = 166
HANDOFF = 5930


def scale(k):
    _natural(k)
    triples, rem = divmod(18+16*k, 3)
    return 4**triples * 2**rem


def _traces(upper):
    """Temporal sequences on two neighbors, packed by tick."""
    first = second = 0
    for t in range(HANDOFF):
        first |= (upper & 1) << t
        second |= ((upper >> 1) & 1) << t
        upper ^= (upper >> 1) | (upper >> 2)
    return first, second


@cache
def _head(d):
    # Ray 182 is the high bit. The two-bit signed register is 1, down.
    pair = d//2 + 2*(d % 2)
    word17 = initial17(1, 0)
    high = pair | (word17 << 2)
    return high, _traces(high | (packed(stock58(201, 2*HANDOFF)) << 19))


def _prefix(toggles, x):
    """All running XORs, including the chosen initial bit x."""
    w = (toggles << 1) | x
    mask = (1 << HANDOFF)-1
    skip = 1
    while skip < HANDOFF:
        w = (w ^ (w << skip)) & mask
        skip *= 2
    return w


def template(b, k):
    """Prepare helper and body with no information about geometric length."""
    _natural(b, k)
    if b >= 4**(k+1):
        raise ValueError("the operand exceeds the available digits")
    body = compile_body(4**k-1-b//4, k)
    targets = (HELPER << (16*k)) | body
    result, (first, second) = _head(b % 4)
    for i in reversed(range(16+16*k)):
        toggles = first | second
        # Helpers are observed 20 ticks earlier than the high body.
        t = 5910 if i >= 16*k else HANDOFF
        x = ((targets >> i) ^ (toggles & ((1 << t)-1)).bit_count()) & 1
        result = (result << 1) | x
        first, second = _prefix(toggles, x), first
    return result


@dataclass(frozen=True)
class Launch:
    b: int
    k: int
    n: int
    unmarked: Row

    @property
    def period(self):
        return PERIOD*scale(self.k)

    @property
    def floor(self):
        return LOW-16*self.k

    @property
    def endpoint(self):
        return ENDPOINT+RIGHT_UNIT*scale(self.k)*self.n

    def __getitem__(self, j):
        return 0 if j == self.endpoint else self.unmarked[j]

    def prefix(self, last):
        """Exact through site last. A marker beyond the cone is omitted."""
        if self.endpoint > last:
            return self.unmarked
        assert self.unmarked[self.endpoint] == 1
        data = self.unmarked.data+stock58(201, self.endpoint-201)+"0"
        return Row(data, self.unmarked.start, self.unmarked.left, stock58(self.endpoint+1, 101))


def install(b, n, k=None):
    _natural(b, n)
    if k is None:
        k = max(0, (b.bit_length()-1)//2)
    w = template(b, k)
    low = LOW-16*k
    upper = Row(f"{w:0{201-low}b}"[::-1], low, right=stock58(201, 101))
    return Launch(b, k, n, mount(upper, low-9))


@dataclass(frozen=True)
class Measurement:
    before: int
    after: int
    signed: tuple[int, int]
    hit: int
    carries: tuple[int, ...]


def replay(device, *, backend="python"):
    """Directly measure the first macrostep, including every digit's full cone."""
    k = device.k
    windows = [(0, 182, 2), (24, 24+184, 2), (5910, 5910+166, 18),
               (5911, 5911+200, 1), (5922, 5922+182, 4)]
    for i in range(k+1):
        t = HANDOFF+8*i
        j = LOW-16*i
        windows.append((t, t+j-16, 34))
    last = max(t+j+width-1 for t, j, width in windows)
    _, words = sample(device.prefix(last), windows, backend)
    initial, old, helper, pulse, moved = words[:5]
    assert packed(helper[:16]) == HELPER and helper[16:] == initial
    hit = int(pulse)
    assert hit == (device.n == 0)
    signed = int(old, 2), int(moved[2:], 2)
    assert signed == (1, 1-hit)
    before, after = int(initial, 2), int(moved[:2], 2)
    reads = [packed(bits) for bits in words[5:]]
    carries = []
    for i, w in enumerate(reads):
        assert (w >> 17) & 1
        carries.append((w >> 16) & 1)
        assert carries[-1] == int(hit and before == 4**(i+1)-1)
        if i < k:
            d = ((w >> 6) & 1)+2*((w >> 3) & 1)
            assert (w & 65535) == word(d)
            z = reads[i+1] >> 16
            out = ((z >> 6) & 1)+2*((z >> 3) & 1)
            before += (3-d)*4**(i+1)
            after += (3-out)*4**(i+1)
    assert before == device.b
    assert after+4**(k+1)*carries[-1] == before+hit
    return Measurement(before, after, signed, hit, tuple(carries))


def certificates():
    """Recompute all finite helper and localization cases for this signed gate."""
    for low in range(64):
        for t in (11, 12):
            outcomes = {evolve(low | ((912783 ^ (h << 18)) << 6) | (s << 26), t) & 15
                        for h in range(2) for s in range(4)}
            assert len(outcomes) == 1
    for d in range(4):
        pair = d//2+2*(d % 2)
        for h in range(2):
            for s in range(16):
                w = pair | ((912783 ^ (h << 18)) << 2) | (s << 22)
                out = evolve(w, 12)
                assert ((out >> 1) & 1)+2*(out & 1) == (d+h) % 4
                next_gate = evolve(HELPER | (w << 16), 20)
                assert next_gate & 3 == 2+int(h and d == 3)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, help="initial counter")
    parser.add_argument("n", type=int, help="geometric countdown")
    parser.add_argument("--high", type=int, help="number of high base-four digits")
    args = parser.parse_args()
    device = install(args.b, args.n, args.high)
    print("period", device.period, "marker", device.endpoint)
    print(replay(device))
