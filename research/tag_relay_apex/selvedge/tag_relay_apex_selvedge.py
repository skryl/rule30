"""Finite Apex programs between two fixed tails, followed by one last read."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from typing import Callable

from research.forward_loom.selvedge.forward_loom_selvedge import stock_word
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel as lane, shared
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, period, turn

WEST = "".join(str(stock(64-r)) for r in range(101))
STARTUP = 0x9fb037f45a2be1592d78c1196d3eb245c730d0774c898310a17facdf9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232fc9


def clocks(t):
    if t < 0:
        raise ValueError("expected a nonnegative duration")
    return 27*(t+12) % 101


def offset(c):
    return 16702+86*c


def quiet(t):
    return (STARTUP >> t) & 1 if t < 662 else stock(-165+10*(t-662))


@lru_cache(maxsize=24)
def spin(c):
    """Merge consecutive identical 23-cell spin commands for one inverse pass."""
    data = ""
    for _ in range(c):
        data = preload(data, 16, SPIN_CLOCK, "python")+word(SPIN, 23)
    z, pairs = int(data[::-1] or "0", 2), []
    for _ in range(16*c):
        pairs.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    return data, tuple(pairs)


def install(c, x, east=0, backend="auto"):
    """The last reader lands one site east of the usual destination."""
    if c < 0 or east not in (0, 1):
        raise ValueError("invalid Apex geometry")
    n = 1291+7*c+east
    dist, date = 1736+9*n, 1500+10*n
    if c:
        frame, pairs = spin(c)
        x = preload(x, 16*c, pairs, backend)+frame
    y = preload(supply(x, backend), TICKS, clock(), backend)
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
    return load(west+lane(n), backend)


@dataclass(frozen=True)
class Command:
    cost: int
    tape: Callable[[str, str], str]
    state: Callable[[int], int]

    def __post_init__(self):
        if self.cost < 1:
            raise ValueError("expected a positive command duration")


def command(op):
    if isinstance(op, Command):
        return op
    if isinstance(op, int):
        if op < 0:
            raise ValueError("negative spin count")
        return Command(period(op), lambda y, backend: install(op, y, 0, backend),
                       lambda i: turn(op, i))
    if isinstance(op, tuple):
        from research.tag_relay_apex.bridge import tag_relay_apex_bridge as bridge
        return Command(bridge.geometry(op)[1],
                       lambda y, backend: load(bridge.target(op, y, backend), backend),
                       lambda i: bridge.station(op, i))
    raise ValueError("expected a spin count, bridge script tuple or Command")


def end_time(ks):
    total = sum(command(k).cost for k in ks)
    return total+offset(clocks(total))+662


@dataclass(frozen=True)
class Panel:
    data: str
    landing: int
    spins: int
    overlap: int

    @property
    def end_time(self):
        return self.landing+662

    def board(self, i):
        if i not in range(16):
            raise ValueError("expected an initial phase in 0..15")
        return Row(self.data+word(PHASES[i], 38), -len(self.data), WEST, "0")


def assemble(program, c, width, backend):
    """Compute a suffix of the western half-line by reversing the commands."""
    target = stock_word(59-width, width-3967)+shared(backend)
    y = install(c, target, 1, backend)
    if len(y) != width+offset(c)-1:
        raise AssertionError("last reader width")
    for op in reversed(program):
        size = len(y)+op.cost
        y = op.tape(y, backend)
        if len(y) != size:
            raise AssertionError("command width")
    return y


@lru_cache(maxsize=4)
def panel(ks, backend="auto"):
    """Compile once, before choosing the initial phase. ks must be a tuple."""
    program = tuple(map(command, ks))
    total = sum(op.cost for op in program)
    c = clocks(total)
    u = total+offset(c)
    margin = 3966+25*u
    if (u % 101, margin % 101) != (25, 46):
        raise AssertionError("misaligned margin")
    # Agreement on 2u consecutive cells proves the whole lower half-line.
    y = assemble(program, c, 3967+9*u, backend)
    if y.startswith(stock_word(111-len(y), 2*u)):
        # Trim to the same residue as the guaranteed margin, keeping WEST literal.
        trim = 2*u-(2*u-len(y)+46) % 101
        return Panel(y[trim:], u, c, 2*u)
    y = assemble(program, c, 3967+24*u, backend)
    if len(y) != margin:
        raise AssertionError("invalid fallback width")
    return Panel(y, u, c, 0)


@dataclass(frozen=True)
class Orbit:
    backend: str
    phases: tuple
    reports: tuple
    width: int
    landing: int
    release: int
    column: str


def replay(ks, i, *, following=202, backend="auto"):
    """Read the stationary register, last packet and entire stationary column."""
    if following < 1:
        raise ValueError("expected at least one stock tick")
    ks = tuple(ks)
    p = panel(ks, backend)
    row = p.board(i)
    phases, reports = [i], []
    points = {}
    t = 0
    for k in ks:
        points[t, 0] = word(PHASES[i], WIDTHS[i])
        # Generic Command values need not use the Apex launch on the way out.
        if not isinstance(k, Command):
            reports.append((t+EVENT, i == 5))
        op = command(k)
        t += op.cost
        i = op.state(i)
        phases.append(i)
    points[t, 0] = word(PHASES[i], WIDTHS[i])
    reports.append((t+EVENT, i == 5))
    landed = turn(p.spins, i)
    points[p.landing, 1] = word(PHASES[landed], WIDTHS[landed])
    points[p.landing, -3966] = shared(backend)
    for t in (p.end_time, p.end_time+following-1):
        points[t, SITE-4095] = stock_word(111+SITE-4095+10*t, 4096)
    windows = ([(t, SITE, 1) for t in range(p.end_time+following)]
               + [(t, j, len(s)) for (t, j), s in points.items()])
    windows.sort()
    name, data = sample(row, windows, backend)
    raw = []
    for (t, j, _), s in zip(windows, data):
        if j == SITE:
            raw.append(s)
        elif s != points[t, j]:
            raise AssertionError(f"wrong register or stock at tick {t}, site {j}")
    for t, bit in reports:
        if int(raw[t]) != bit:
            raise AssertionError(f"wrong phase read at tick {t}")
    for t in range(p.landing, len(raw)):
        if int(raw[t]) != quiet(t-p.landing):
            raise AssertionError(f"wrong terminal column at tick {t}")
        if t >= p.end_time and int(raw[t]) != stock(111+SITE+10*t):
            raise AssertionError(f"shifted terminal stock at tick {t}")
    return Orbit(name, tuple(phases), tuple(t for t, b in reports if b), len(row.data),
                 p.landing, p.end_time, "".join(raw))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=range(16))
    parser.add_argument("spins", nargs="*", type=int, help="stationary spin counts")
    args = parser.parse_args()
    r = replay(args.spins, args.phase)
    print("Stationary phases", " → ".join(map(str, r.phases)))
    print("High samples at the phase reads", r.reports)
    print(f"{r.width} patch sites, last landing at {r.landing}, stock from {r.release}")


if __name__ == "__main__":
    main()
