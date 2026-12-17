"""Four raw records, two address decisions and a recurring multiplexer.

Use ordinary Rule 30 on a finite patch. Bit j denotes site t-j at tick t.
The data-dependent dates below select observations only.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward.quarter.forward_quarter import bit
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct
from research.general.rule30.rule30 import Row


STEMS = (0x4F3629B9C5B9, 0x184F598BC5B9, 0x1DBF9D3D1D9A9, 0x196DA7C7BD9A9)
DURATIONS = (9760, 12028, 7264, 3716)
DELAYS = ((314, 48, 310, 200), (6, 312, 4, 296),
          (40, 104, 16, 218), (4, 60, 364, 62))
RAYS = (49, 50, 51, 53)
CYCLE = sum(DURATIONS)
OFFSET = 2860
MUX_STEM = 0x163AF0CA61B29


@dataclass(frozen=True)
class Word:
    left: int
    right: int
    z: int
    d: int

    def __post_init__(self):
        if any(b not in (0, 1) for b in self.values):
            raise ValueError("Supply four bits")

    @property
    def values(self):
        return self.left, self.right, self.z, self.d

    def seed(self, phase=0, scratch=0, suffix=0):
        if not 0 <= phase < 4 or scratch not in (0, 1) or suffix < 0:
            raise ValueError("Invalid phase, scratch or upper suffix")
        data = sum(b << j for b, j in zip(self.values, RAYS))
        return STEMS[phase] | data | (scratch << 52) | (suffix << 54)

    def address(self, phase):
        return (self.left, self.right, self.left ^ self.right, self.left)[phase]

    def enable(self, phase):
        return (self.left | self.z, 1, 1, self.left | (1-self.right))[phase]

    def gap(self, phase):
        return DELAYS[phase][self.left+2*self.right]

    def next(self, phase):
        a, e = self.address(phase), self.enable(phase)
        return Word(self.left ^ (phase == 3), self.right ^ (phase != 3),
                    self.z ^ (a & e), self.d ^ ((1-a) & e))

    def scratch(self, phase, c):
        x, y, z = self.left, self.right, self.z
        return c ^ (1-(x | y), 1 ^ y ^ z, (1-x) & z, x | z)[phase]

    def cycle(self):
        return Word(1-self.left, 1-self.right, self.z ^ (1-self.left),
                    self.d ^ ((1-self.left) & (self.right == self.z)))

    def mux(self):
        return self.z if self.right else 1-self.left


def read(x):
    return Word(*(bit(x, j) for j in RAYS))


def phase(x):
    p = (1-bit(x, 46))+2*bit(x, 47)
    if x < 0 or x % (1 << 49) != STEMS[p]:
        raise ValueError("Not a valid register stem")
    return p


def advance(x, compare=False):
    """At a write, replay the reload and next write, optionally on a comparison row."""
    p = phase(x)
    w = read(x)
    delay = w.gap(p)
    loaded = direct(x, 54, delay)
    end = direct(loaded, 54, DURATIONS[p]-delay)
    if (read(loaded) != w or phase(end) != (p+1) % 4 or read(end) != w.next(p)
            or bit(end, 52) != w.scratch(p, bit(x, 52))):
        raise AssertionError(("write or reload", p, w))
    if compare:
        y = x ^ (1 << (49 if p == 0 else 50))
        changed = read(y)
        other = read(advance(y))
        if changed.gap(p) == delay:
            raise AssertionError(("delay", p, w))
        if p != 3 and changed.address(p) == w.address(p):
            raise AssertionError(("selection", p, w))
        if p in (1, 2) and (other.d == read(end).d or other.z == read(end).z):
            raise AssertionError(("destinations", p, w))
        if p == 3 and (other.d ^ read(end).d) != 1-w.left:
            raise AssertionError(("enable", p, w))
    return end


def multiplexer(y):
    """Start on the simultaneous raw mux cut and check one full operation."""
    if y % (1 << 49) != MUX_STEM:
        raise ValueError("Not at the multiplexer")
    x = direct(y, 54, CYCLE)
    if x % (1 << 49) != MUX_STEM or bit(x ^ y, 53) != read(y).mux():
        raise AssertionError("Incorrect mux")
    return x


def native(x):
    """Full moving windows and three isolated edits in physical coordinates."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    if phase(x):
        raise ValueError("The physical demonstration starts in phase zero")
    row = Row(bin(x)[2:], 1-x.bit_length())
    t, y = 0, x
    dates = {OFFSET, OFFSET+CYCLE}
    for p in range(4):
        dates.update((t, t+read(y).gap(p), t+DURATIONS[p]))
        y = advance(y)
        t += DURATIONS[p]
    windows = [(t, t-53, 54) for t in sorted(dates)]
    backend, values = sample(row, windows)
    last, y = 0, x
    for (t, _, _), value in zip(windows, values, strict=True):
        y = direct(y, 54, t-last)
        if int(value, 2) != y:
            raise AssertionError(("physical window", t))
        last = t
    y = direct(x, 54, OFFSET)
    t = OFFSET+CYCLE
    for j in (49, 50, 51):
        z = multiplexer(y ^ (1 << j))
        _, values = sample(row, [(t, t-53, 1)], flip=(OFFSET, OFFSET-j))
        if int(values[0]) != bit(z, 53):
            raise AssertionError(("physical edit", j))
    return backend


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=0, choices=range(16), help="low bit L, then R, Z, D")
    parser.add_argument("--visits", type=int, default=16)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    x = Word(*bits(args.bits, 4)).seed()
    print(f"seed={x:#x}, width=54")
    if args.native:
        print(native(x))
    print("  write p LRZD  reload  next changes")
    t = 0
    for _ in range(args.visits):
        p, w = phase(x), read(x)
        target = "Z" if w.address(p) else "D"
        changes = "L" if p == 3 else "R"
        if w.enable(p):
            changes += " and "+target
        word = "".join(map(str, w.values))
        print(f"{t:7} {p} {word} {t+w.gap(p):7}  {changes}")
        x = advance(x, compare=True)
        t += DURATIONS[p]


if __name__ == "__main__":
    main()
