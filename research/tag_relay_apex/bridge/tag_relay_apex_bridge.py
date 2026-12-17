"""A stationary sixteen-phase command via a moving Holly Four program."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.overview.tag_relay_apex_cross_land import ARRIVE as CROSS, supply as enter
from research.tag_relay_apex.overview.tag_relay_apex_cross_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import seed
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE as LIFT, supply as leave
from research.tag_relay_apex.bridge import tag_relay_sixteen_switch as switch

SHORT = {
    "plain": (),
    "key": ("A",),
    "merge": ("F",),
    "odd": ("AACC",),
    "even": ("DDD"+"S"*12,),
    "drop": ("FACC",),
}
FULL_COST = 541678


def compile(table):
    """Relabel both ends of a table before building the shared program."""
    table = tuple(table)
    if len(table) != 16 or any(i not in range(16) for i in table):
        raise ValueError("expected a 16-entry map on 0..15")
    middle = tuple(LIFT.index(table[CROSS.index(j)]) for j in range(16))
    return switch.compile(middle)


def station(scripts, i):
    if i not in range(16):
        raise ValueError("expected an input phase in 0..15")
    return LIFT[switch.act("".join(scripts), CROSS[i])]


def geometry(scripts):
    """Return the lane distance parameter and stationary duration."""
    n, t = 1399, 18014
    for _, w, d in switch.steps("".join(scripts)):
        n += w-d
        t += d+10*(w-d)
    return n, t


@lru_cache(maxsize=12)
def target(scripts, future="", backend="auto"):
    """Return the common launch target without receiving an input label."""
    n, _ = geometry(scripts)
    y = switch.supply(scripts, leave(future, backend), backend)
    tail = preload(enter(y, backend), TICKS, clock(), backend)
    dist, date = 1736+9*n, 1500+10*n
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    start = preload(tail+word(FACE, WIDTH)[:-2], date, rim, backend)
    return start+panel(n)


def board(scripts, i, future="", *, left="0", right="0", backend="auto"):
    return seed(i, target(tuple(scripts), future, backend), left, right, backend)


def replay(scripts, i, future="", *, left="0", right="0", backend="auto"):
    """Check the receiver message, every Four handoff and the final continuation."""
    row = board(scripts, i, future, left=left, right=right, backend=backend)
    n, period = geometry(scripts)
    if row.start != -period-len(future):
        raise AssertionError(("setup", row.start, period))
    points = [(3411+10*n, n-1150, 38)]
    expected = [word(MESSAGES[i], 38)]
    t, site, j = 3581+10*n, n-1229, CROSS[i]
    points.append((t, site, len(words()[0][j])))
    expected.append(words()[0][j])
    for script in scripts:
        face, edges = switch.controls(script, backend)
        t += len(edges)
        site += len(edges)-len(face)
        j = switch.act(script, j)
        shell = words()[0][j]
        points.append((t, site, len(shell)))
        expected.append(shell)
    if site != 170 or t+443 != period:
        raise AssertionError(("handoff", t, site, period))
    out = LIFT[j]
    points.append((period, -len(future), len(future)+WIDTHS[out]))
    expected.append(future+word(PHASES[out], WIDTHS[out]))
    name, result = sample(row, points, backend)
    if result != expected:
        fail = next(k for k, (a, b) in enumerate(zip(result, expected)) if a != b)
        raise AssertionError((points[fail], result[fail], expected[fail]))
    return name, period, out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=tuple(SHORT)+("full",))
    parser.add_argument("phase", type=int, choices=range(16))
    parser.add_argument("--future", default="011101")
    opt = parser.parse_args()
    code = compile((i*i+3*i+7) % 16 for i in range(16)) if opt.command == "full" else SHORT[opt.command]
    method, ticks, label = replay(code, opt.phase, opt.future)
    print(f"{method} returned phase {label} after {ticks} ticks")
