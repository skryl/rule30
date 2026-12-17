"""Find and replay all 286 bare Flare contacts of a long blank beam.

One physical bit is preceded by unmodified Flare and followed by
386 zeros. Once this much is fixed, nothing further east affects the
decision at site 2. The code rebuilds Lean's certificate from scratch.
"""

from research import REPO_ROOT
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re

from research.flare.first.flare_first import bit, flight, step
from research.general.orbits.orbits import first
from research.general.rule30.rule30 import Row


ROOT = REPO_ROOT
EXTENT = 386


@cache
def profiles():
    text = (ROOT/"Rule30/CompassQueueFlareShield.lean").read_text()
    section = text.split("def shield :")[1].split("open Center")[0]
    shields = [int(w, 16) for w in re.findall(r"=> (0x[0-9a-f]+)", section)]
    assert len(shields) == 11
    return [(pulse, span, [(age, (start+39*age-(age//2 if pulse else 0)) % 143, mask)
                           for age, mask in enumerate(values)])
            for pulse, span, start, values in [(0, 9, 18, shields), (1, 5, 47, flight())]]


def background(p, n):
    return sum(bit(p+i) << i for i in range(n))


@dataclass(frozen=True, order=True)
class Contact:
    blanks: int
    ticks: int
    age: int
    offset: int
    pulse: int

    def code(self):
        return (self.ticks | (self.ticks+self.offset+13) << 9 |
                self.age << 18 | self.pulse << 23)

    def alarm(self, a):
        if self.pulse:
            return self.ticks+2*(a+self.offset)-self.age%2-1
        return None


@cache
def find(phase, b):
    if phase not in range(143) or b not in (0, 1):
        raise ValueError("expected phase 0..142 and one bit")
    extent = 1064
    x = background(phase-extent, extent) | b << extent
    y = background(phase-extent, 2*extent)
    choices = []
    for t in range(383):
        origin = extent-t
        diff = x ^ y
        lo = (diff & -diff).bit_length()-1-origin
        for pulse, span, states in profiles():
            for j, p, mask in states:
                a = lo - ((phase+39*t+lo-p) % 143)
                if a+span+1 < lo:
                    continue
                v = (x >> (origin+a)) % (1 << span)
                if (mask >> v) & 1:
                    choices.append(Contact(max(0, t+a+span-1), t, j, a, pulse))
        x, y = step(x), step(y)
    assert len({c.pulse for c in choices}) == 1
    return min(choices)


def certificates():
    outcomes = packed = 0
    tally = Counter()
    for p in range(143):
        tally[find(p, 0).pulse, find(p, 1).pulse] += 1
        for b in range(2):
            e = find(p, b)
            assert e.blanks <= EXTENT and -7 <= e.offset <= 6
            packed |= e.code() << (24*(2*p+b))
            outcomes |= e.pulse << (2*p+b)
    lean = (ROOT/"Rule30/FlareBeamTable.lean").read_text()
    for field, value in (("encoded", packed), ("outcomes", outcomes)):
        word = lean.split(f"def {field} : Nat := ", 1)[1].splitlines()[0]
        if value != int(word, 16):
            raise AssertionError(f"{field} certificate mismatch")
    return tally


def replay(phase, b, tail="0", *, backend="auto"):
    """Check every tick at site 2 through a finite horizon."""
    c = find(phase, b)
    a = (phase-38) % 143 + 3*143
    left = "".join(str(bit(phase-1-k)) for k in range(143))
    row = Row(str(b)+"0"*EXTENT, a, left, tail)
    end = c.alarm(a)
    name, hit = first(row, "00", 2*a+420, backend, site=2, vertical=True)
    if hit != end:
        raise AssertionError((phase, b, a, c, hit, end))
    return name, a, hit


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("phase", type=int, nargs="?", default=124)
    p.add_argument("--tail", default="0")
    p.add_argument("--certificates", action="store_true")
    args = p.parse_args()
    if args.certificates:
        print(certificates())
    for b in range(2):
        print(b, find(args.phase, b), replay(args.phase, b, args.tail))
