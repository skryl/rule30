"""Long final Apex reads with the same period-101 absolute phase."""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom.selvedge.forward_loom_selvedge import stock_word
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel, shared
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, turn
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import Panel, clocks, command, offset, quiet


@lru_cache(maxsize=48)
def stack(c, backend="auto"):
    """A physical face and the common pair trace of c consecutive spins."""
    if c < 0:
        raise ValueError("negative spin count")
    if c == 0:
        return "", ()
    if c == 1:
        return word(SPIN, 23), SPIN_CLOCK
    first, pairs = stack(c//2, backend)
    rest, _ = stack(c-c//2, backend)
    data = preload(rest, len(pairs), pairs, backend)+first
    z, trace = int(data[::-1], 2), []
    for _ in range(16*c):
        trace.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    return data, tuple(trace)


def assemble(program, c, width=3967, backend="auto"):
    """Compute a suffix ending at site −1 using a common long-distance read."""
    if width < 3967:
        raise ValueError("expected a width of at least 3967")
    target = stock_word(59-width, width-3967)+shared(backend)
    face, edge = stack(c, backend)
    data = preload(target, len(edge), edge, backend)+face if c else target
    n = 1292+7*c
    dist, date = 1736+9*n, 1500+10*n
    y = preload(supply(data, backend), TICKS, clock(), backend)
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
    y = load(west+panel(n), backend)
    if len(y) != width+offset(c)-1:
        raise AssertionError("wrong shifted reader width")
    for op in reversed(program):
        op = command(op)
        size = len(y)+op.cost
        y = op.tape(y, backend)
        if len(y) != size:
            raise AssertionError("wrong program width")
    return y


def timing(ks, r):
    if r < 0:
        raise ValueError("expected a nonnegative extension")
    total = sum(command(k).cost for k in ks)
    c = 101*r+clocks(total)
    return c, total+offset(c)


def full(ks, r, backend="auto"):
    """Full periodic encoding. For a short replay, use suffix instead."""
    c, u = timing(ks, r)
    data = assemble(ks, c, 3967+24*u, backend)
    return Panel(data, u, c, 0)


@lru_cache(maxsize=4)
def segment(ks, r, backend="auto"):
    c, _ = timing(ks, r)
    return assemble(ks, c, 3967, backend)


def suffix(ks, i, r, backend="auto"):
    """An exact suffix for the column through landing + 3082, inclusive."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    data = segment(tuple(ks), r, backend)
    return Row(data+word(PHASES[i], 38), -len(data))


def replay(ks, i, r, *, following=202, backend="auto"):
    if not 1 <= following <= 2421:
        raise ValueError("expected from one to 2421 stock ticks")
    ks = tuple(ks)
    c, u = timing(ks, r)
    row = suffix(ks, i, r, backend)
    phases = [i]
    t, points = 0, {}
    for k in ks:
        points[t, 0] = word(PHASES[i], WIDTHS[i])
        op = command(k)
        i = op.state(i)
        phases.append(i)
        t += op.cost
    points[t, 0] = word(PHASES[i], WIDTHS[i])
    points[t+EVENT, SITE] = str(int(i == 5))
    j = turn(c, i)
    points[u, 1] = word(PHASES[j], WIDTHS[j])
    for t in range(662+following):
        points[u+t, SITE] = str(quiet(t))
    windows = sorted((t, j, len(s)) for (t, j), s in points.items())
    engine, data = sample(row, windows, backend)
    for (t, j, _), s in zip(windows, data):
        if s != points[t, j]:
            raise AssertionError(f"wrong terminal orbit at tick {t}, site {j}")
        if t >= u+662 and int(s) != stock(111+SITE+10*t):
            raise AssertionError("incorrect terminal stock")
    return engine, tuple(phases), u+662


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("phase", type=int, choices=range(16))
    cli.add_argument("extension", type=int)
    cli.add_argument("spins", nargs="*", type=int)
    args = cli.parse_args()
    name, labels, release = replay(args.spins, args.phase, args.extension)
    print(f"{name}, phases {labels}, stock from {release}")
