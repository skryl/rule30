"""A three-tick stationary alarm for a parity counter or two raw inputs.

The native scan inspects all three-bit windows starting at tick zero.
The all-time equivalences are proved in BeatThreshold and BeatSwitchRun.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_clock_rail_beat as meter
from research.general.orbits.orbits import EXE, cone, first, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse

WORD = "101"
MASK = (1 << 60)-1


@lru_cache(maxsize=1)
def phases():
    """One full cycle of the blank field, packed from east to west."""
    w = 0xC3E527ABB3C80F5
    out = []
    for _ in range(12):
        out.append(w)
        w = ((w >> 1 | w << 59) ^ (w | w << 1 | w >> 59)) & MASK
    assert w == out[0]
    return tuple(out)


def idle(t, x):
    return phases()[t % 12] >> ((24-x) % 60) & 1


def switch(m, a, b):
    """Two literal inputs, both high in the undisturbed background."""
    if m < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected nonnegative distance and two bits")
    x = 124+60*m
    assert idle(0, x) == idle(0, x+5) == 1
    data = str(int(a))+"".join(str(idle(0, x+j)) for j in range(1, 5))+str(int(b))
    left = "".join(str(idle(0, x-j-1)) for j in range(60))
    right = "".join(str(idle(0, x+6+j)) for j in range(60))
    return Row(data, x, left, right)


@lru_cache(maxsize=4)
def cap(r):
    """Prewind the common checkerboard using only the idle field and cutoff."""
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin for prewinding")
    drive = "".join(str(idle(t, t-r)+2*idle(t, t-r+1)) for t in range(60))
    return _inverse("10", r, (drive*(r//60+1))[:r])


def close(row, r):
    if r < 0 or r % 12:
        raise ValueError("expected cutoff on phase zero")
    data = cap(r)+cone(row, -r, row.start+len(row.data))
    return Row(data, -4*r-2, "01", row.right)


def install(program, a, z=0):
    """Prepare the threshold z before running, independently of the result."""
    if z < 0:
        raise ValueError("expected a nonnegative threshold")
    g, row = meter.install(program+("+" if z % 2 == 0 else "."), a)
    r = g.base+60*(z//2)+4
    return r, close(row, r)


@dataclass(frozen=True)
class Alarm:
    engine: str
    through: int
    start: int | None

    @property
    def rang(self):
        return self.start is not None


def watch(row, through, *, backend="auto"):
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast for these boards")
    engine, t = first(row, WORD, through, backend, site=0, vertical=True)
    return Alarm(engine, through, None if t is None else t-2)


def threshold(program, a, z=0, *, backend="auto"):
    r, row = install(program, a, z)
    return watch(row, r+12, backend=backend)


def nand(m, a, b, *, backend="auto"):
    row = switch(m, a, b)
    # Same horizon for all four inputs.
    return watch(row, 392+180*m, backend=backend)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    gate = sub.add_parser("threshold", help="alarm iff the final result is at most z")
    gate.add_argument("program", help="legal parity script over +-.~OEoe")
    gate.add_argument("a", type=int, choices=(0, 1))
    gate.add_argument("z", type=int, nargs="?", default=0)
    sw = sub.add_parser("nand", help="alarm iff a or b is low")
    sw.add_argument("m", type=int, help="distance parameter, starting at zero")
    sw.add_argument("a", type=int, choices=(0, 1))
    sw.add_argument("b", type=int, choices=(0, 1))
    args = p.parse_args()
    if args.action == "threshold":
        print(threshold(args.program, args.a, args.z))
    else:
        out = nand(args.m, args.a, args.b)
        print(out)
        if out.rang:
            _, (bit,) = sample(switch(args.m, args.a, args.b), [(out.start, 4, 1)])
            print("At the first match, site +4 carries", bit)
