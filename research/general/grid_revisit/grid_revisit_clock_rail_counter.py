"""Run an unbounded counter into a fixed all-tick detector on one Rule 30 row.

The standard test repeats each command 53 times with c=53*z+19.
It accepts a legal program ending with value at most z (unless inhibited).
Other spacings and c values allow custom receivers with the same geometry.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_guard as guard
from research.general.grid_revisit import grid_revisit_clock_rail as rail
from research.general.orbits.orbits import EXE, ports, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse


@dataclass(frozen=True)
class Layout:
    m: int  # number of commands after expansion, excluding the last hold
    c: int  # spacing parameter for the closing window
    n: int  # ray at rail entry relative to s
    d: int  # tick at rail entry
    k: int  # number of idle fields
    s: int  # eastern origin
    r: int  # beginning of the 232-tick closure

    def cell(self, j, delta, offset):
        """Absolute location from the guard record coordinates."""
        t, x = guard.cell(j, delta, offset)
        return t, self.s+x


def layout(m, c, extra=0):
    if min(m, c, extra) < 0:
        raise ValueError("expected nonnegative dimensions")
    n, d = 22+1816*(m+1), 4+1275*(m+1)
    k = max(c+36, (15*c+2*d+450)//218)+extra
    return Layout(m, c, n, d, k, n+218*k-15*c-d-1, d+15*c+495*k-232)


def _clock(p, ticks):
    phases = rail.phases()
    drive = "".join(str((w >> 711 & 1)+2*(w >> 710 & 1))
                    for w in phases[p:]+phases[:p])
    return (drive*(ticks//15+1))[:ticks]


@lru_cache(maxsize=4)
def cap(r):
    """Prewind a checkerboard under the common, unperturbed 15-tick drive."""
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin before assembling this installation")
    target = "10"*116+_inverse("1", 232, _clock(8, 232))
    return _inverse(target, r, _clock(11, r))


def install(program, c=19, repeat=53, inhibit=False, extra=0):
    """Only command literals and public dimensions are used during loading."""
    if set(program)-guard.CODES.keys() or repeat < 1:
        raise ValueError("expected +, - and . commands and a positive repeat count")
    g = layout(len(program)*repeat, c, extra)
    bits = "".join(guard.CODES[x]*repeat for x in program)+("01" if inhibit else "10")
    records = "".join(f"{guard.word(int(b)):0908b}" for b in reversed(bits))
    head = f"{guard.ADAPTER[0]<<3:022b}"
    gap = (f"{rail.phases()[11]:0713b}"*g.k)[1:]
    row = Row(cap(g.r)+gap+records+head, -1160-4*g.r, "01", "0")
    if row.start+len(row.data) != g.s+1:
        raise AssertionError("misaligned counter row")
    return g, row


@dataclass(frozen=True)
class Result:
    engine: str
    zero: int
    control: int
    first: tuple[int, int] | None


def replay(program, z=0, *, inhibit=False, flip=False, backend="auto", repeat=53, c=None):
    """Observe the last hold, then scan all 218 stationary ports at every tick.

    The optional intervention toggles the computed control cell at the last
    hold. It does not change either the row loader or the detector.
    """
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    if z < 0:
        raise ValueError("expected a nonnegative threshold")
    g, row = install(program, repeat*z+19 if c is None else c, repeat, inhibit)
    zero, control = g.cell(g.m, 1, 0), g.cell(g.m, 3, 3)
    _, (a, b) = sample(row, [(*zero, 1), (*control, 1)], backend)
    engine, hit = ports(row, rail.MARKER, g.r+232, 218, backend,
                        site=-773, flip=control if flip else None)
    return Result(engine, int(a), int(b), hit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="+ increment, - decrement, . hold")
    parser.add_argument("--threshold", type=int, default=0)
    parser.add_argument("--inhibit", action="store_true")
    parser.add_argument("--flip", action="store_true", help="diagnostic last-control edit")
    args = parser.parse_args()
    print(replay(args.program, args.threshold, inhibit=args.inhibit, flip=args.flip))
