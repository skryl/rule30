"""Compile any choice of the eight register states into a single raw Rule 30 bit.

Each command reads all nine cells through the ordinary orbit and emits
one bit. It consumes 159 new rays in 112 ticks. The emitted bit can
start a new arithmetic counter.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import (
    COMMANDS, WORDS, frames, install, prepare, state,
)


@dataclass(frozen=True)
class Part:
    mask: int
    width: int
    word: int
    trace: str


PARTS = (
    Part(153, 10, 0x32B, "21221200212"),
    Part(100, 13, 0xE2A, "1220121221212"),
    Part(103, 13, 0x92A, "1200012200212"),
    Part(139, 16, 0xAAA6, "212121212121212"),
    Part(129, 16, 0xA39A, "212201212121212"),
    Part(35, 13, 0x533, "0202021221212"),
    Part(118, 16, 0x8FB0, "221212002020122"),
    Part(17, 10, 0x2AA, "21212121212"),
    Part(136, 10, 0x8B, "02012221212"),
    Part(254, 13, 0x17B0, "2121220202020"),
    Part(32, 13, 0x1DD6, "2012212121212"),
    Part(69, 13, 0x18F2, "2121212121212"),
    Part(84, 16, 0x6AC6, "122012201220122"),
    Part(0, 10, 0x9B, "02002020202"),
    Part(85, 10, 0x255, "22012201220"),
)


def advance(mask, op):
    """Pull a Boolean truth table back through a register operation."""
    return sum(((mask >> int(x)) & 1) << i for i, x in enumerate(COMMANDS[op].action))


@dataclass(frozen=True)
class Entry:
    part: int
    invert: bool
    left: int
    middle: int
    right: int

    @property
    def path(self):
        return "A"*self.left+"P"+"A"*self.middle+"P"+"A"*self.right

    @property
    def packed(self):
        return self.part+(int(self.invert) << 4)+(self.left << 5)+(self.middle << 9)+(self.right << 13)

    @property
    def mask(self):
        m = PARTS[self.part].mask
        for op in reversed(self.path):
            m = advance(m, op)
        return m ^ (255 if self.invert else 0)


@lru_cache(maxsize=1)
def compile_all():
    """Enumerate the placements of two P commands within a fixed budget."""
    result = {}
    for k, part in enumerate(PARTS):
        n = (157-120-part.width)//3
        assert 120+3*n+part.width == 157 and 82+2*n+len(part.trace) == 111
        for i in range(n+1):
            for j in range(n+1-i):
                for b in (False, True):
                    e = Entry(k, b, i, j, n-i-j)
                    result.setdefault(e.mask, e)
    if len(result) != 256:
        raise AssertionError("incomplete table")
    return tuple(result[i] for i in range(256))


def rom():
    """Sixteen rows of 16 little-endian 17-bit command records."""
    table = compile_all()
    for i in range(0, 256, 16):
        yield sum(entry.packed << (17*j) for j, entry in enumerate(table[i:i+16]))


def append(c, mask):
    if not 0 <= mask < 256:
        raise ValueError("expected an eight-bit truth table")
    e = compile_all()[mask]
    p = PARTS[e.part]
    for key in e.path:
        op = COMMANDS[key]
        c.append(op.word, op.width, op.trace[::-1])
    c.append(p.word, p.width, p.trace[::-1])
    c.append(2*e.invert, 2, "2" if e.invert else "0")


@lru_cache(maxsize=256)
def section(mask):
    c = _Compiler()
    append(c, mask)
    assert (c.width, c.depth) == (159, 112)
    return f"{c.word:0159b}"


def bare(q, mask):
    """Install a raw frame directly, for checking all 2,048 local cases."""
    if not 0 <= q < 8:
        raise ValueError("expected a state from 0 through 7")
    bits = section(mask)+f"{WORDS[q]:09b}00"
    return Row(bits, 1-len(bits), "0", "0")


def replay(data, flag, code, mask, backend="auto"):
    """The whole load and decision run on one finite row with blank tails."""
    start = install(data, flag, code)
    c = prepare(len(data), flag, code)
    width = c.width
    append(c, mask)
    assert c.width == width+159
    bits = f"{c.word >> width:0159b}"+start.data
    row = Row(bits, 1-len(bits), "0", "0")
    probes = list(frames(len(data), code))
    t = probes[-1][0]+112
    probes.append((t, t+row.start, 1))
    engine, raw = sample(row, probes, backend)
    return engine, tuple(raw[:-1]), int(raw[-1])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("flag", type=int, choices=(0, 1))
    p.add_argument("code")
    p.add_argument("mask", type=lambda s: int(s, 0))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    engine, words, bit = replay(args.data, args.flag, args.code, args.mask, args.backend)
    t, x, _ = list(frames(len(args.data), args.code))[-1]
    print(engine, "register states", *map(state, words))
    print("tick", t+112, "site", x+112-159, "decision", bit)


if __name__ == "__main__":
    main()
