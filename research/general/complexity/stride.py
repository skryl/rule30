"""Reconstruct and replay moving registers on a repeating four-cell tail.

Each observation moves one site west in two ticks. The complete run is
determined by a finite starting word and two periodic backgrounds.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cached_property

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def two_ticks(x):
    """F in the ray frame is the ordinary rule with its output shifted."""
    y = x ^ ((x << 1) | (x << 2))
    return y ^ ((y << 1) | (y << 2))


def advance(x, w):
    """Return the next w sites. No value farther east is used."""
    if not (x & 1 or (x ^ ((x << 1) | (x << 2))) & 4):
        raise ValueError("two-tick guard is absent")
    return (two_ticks(x | (4 << w)) >> 3) & ((1 << w) - 1)


def columns(p, w, packed):
    """Read the first four columns of p bits and recover the rest uniquely."""
    mask = (1 << p) - 1
    b, c, d, e = [packed >> (p*i) & mask for i in range(4)]
    if (b | (d ^ (c | b))) != mask:
        raise ValueError("not shielded from the next eastern cell")
    a = 0
    for i in range(w):
        yield b
        rotated = (b >> 1) | ((b & 1) << (p-1))
        nxt = rotated ^ (d | c) ^ ((d ^ (c | b)) | (c ^ (b | a)))
        if i == 0 and e != nxt:
            raise ValueError("inconsistent fourth column")
        a, b, c, d = b, c, d, nxt
    if (b, c, d) != (0, 0, mask):
        raise ValueError("missed periodic supply")


@dataclass(frozen=True)
class Bank:
    width: int
    origin: int
    rotation: int = 0
    period: int = 16

    @cached_property
    def words(self):
        lanes = list(columns(self.period, self.width, self.origin))
        result = tuple(sum(((lane >> ((j+self.rotation) % self.period)) & 1) << i
                           for i, lane in enumerate(lanes))
                       for j in range(self.period))
        if len(set(result)) != self.period:
            raise ValueError("phase collision")
        for i, word in enumerate(result):
            if advance(word, self.width) != result[(i+1) % self.period]:
                raise ValueError("column and forward calculations disagree")
        return result

    def row(self, phase, east="0"):
        word = self.words[phase % self.period]
        return Row(f"{word:0{self.width}b}", 1-self.width, "0010", east)

    def replay(self, phase, turns, *, east="0", backend="auto"):
        visits = list(turns)
        if not visits or any(t < 0 for t in visits):
            raise ValueError("supply nonnegative observation dates")
        # Include 12 cells of periodic stock west of every moving register.
        probes = [(2*t, 1-self.width-t-12, self.width+12) for t in visits]
        engine, raw = sample(self.row(phase, east), probes, backend)
        states = []
        for t, bits in zip(visits, raw, strict=True):
            label = self.words.index(int(bits[12:], 2))
            if label != (phase+t) % self.period or bits[:12] != "0100"*3:
                raise ValueError(f"wrong phase or supply on turn {t}")
            states.append(label)
        return engine, states


SMALL = Bank(32, 12587261818395784671)
PLAIN = Bank(341, 13228037817368894254, 7)
SITES = (338, 331, 266, 16)
SOURCE = Bank(5067, 6256769844117220267)
WIDE = Bank(5069, 0xfffbfffbabababab55510004fdfd5757, period=32)


def drives(packed, period=16):
    """Test for doubling by two new sites using only the first three columns."""
    mask = (1 << period) - 1
    b, c, d = [packed >> (period*i) & mask for i in range(3)]
    # At an even turn d = [b=c]. At an odd turn b=c=1.
    even = mask // 3
    odd = mask ^ even
    return ((b ^ c ^ d) & even == even and (b & c) & odd == odd
            and d.bit_count() % 2 == 1)


def coupling():
    """Trace the new pair (low bit first) alongside the original frame."""
    carry = 0
    for t, x in enumerate(WIDE.words):
        y = SOURCE.words[t % 16]
        if x >> 2 != y:
            raise ValueError("the western register was disturbed")
        if t % 2 == 0:
            if (x & 3) != 1 + 2*carry:
                raise ValueError("expected (1, stored bit)")
        elif (x & 3) != carry:
            raise ValueError("expected (stored bit, 0)")
        carry ^= (y >> 2) & 1
    return carry


def read(word):
    """Simultaneous low-to-high binary digits on the 341-cell board."""
    return sum((word >> r & 1) << j for j, r in enumerate(SITES))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--phase", type=int, default=0)
    parser.add_argument("--turns", type=int, nargs="+", default=[0, 1, 2, 7, 8, 15, 16, 4097])
    parser.add_argument("--east", default="0")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b in SMALL, PLAIN, WIDE:
        engine, states = b.replay(args.phase, args.turns, east=args.east, backend=args.backend)
        print(engine, "width", b.width, "phases", *states)
    if not drives(SOURCE.origin) or coupling():
        raise ValueError("bad sixteen-turn drive")
    print("four physical sites", *[read(word) for word in PLAIN.words])


if __name__ == "__main__":
    main()
