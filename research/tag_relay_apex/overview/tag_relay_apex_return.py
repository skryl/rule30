"""Repeated stationary 16-way returns with independently chosen extra spins."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_land import ARRIVE, supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import DELAY, panel, point
from research.tag_relay_apex.launch.tag_relay_apex_launch import START, load, pulse
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock

SPIN_CLOCK = tuple(evolve(SPIN, t) & 3 for t in range(16))


def period(k):
    return 16692+86*k


def distance(k):
    return 1291+7*k


def turn(k, i):
    return (ARRIVE[i]+k) % 16


def issue(k, future="", backend="auto"):
    """Install one turn. There is no phase or previous output argument."""
    if k < 0:
        raise ValueError("negative spin count")
    n = distance(k)
    dist, date = 1736+9*n, 1500+10*n
    y = future
    for _ in range(k):
        y = preload(y, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
    y = preload(supply(y, backend), TICKS, clock(), backend)
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
    data = load(west+panel(n), backend)
    if len(data) != len(future)+period(k):
        raise AssertionError("turn geometry")
    return data


@lru_cache(maxsize=12)
def tape(ks, future="", backend="auto"):
    for k in reversed(ks):
        future = issue(k, future, backend)
    return future


def board(i, ks, future="", *, left="0", right="0", backend="auto"):
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    lower = tape(tuple(ks), future, backend)
    return Row(lower+word(PHASES[i], WIDTHS[i]), -len(lower), left, right)


def replay(i, ks=(0,), future="", *, left="0", right="0", backend="auto"):
    """Read all labels, receiver faces and contacts on one unedited orbit."""
    ks = tuple(ks)
    row = board(i, ks, future, left=left, right=right, backend=backend)
    labels, points, t = [i], [], 0
    for k in ks:
        n = distance(k)
        date, site = point(n, 0)
        points += [(t+662, START, 400), (t+date, site-WIDTH, WIDTH)]
        points.extend((t+u, j, 1) for u, j in (point(n, r) for r in range(28)))
        points.append((t+date+TICKS, n-1182, 38))
        i = turn(k, i)
        t += period(k)
        points.append((t, 0, WIDTHS[i]))
        labels.append(i)
    if future:
        points.append((t, -len(future), len(future)))
    if not points:
        points.append((0, 0, WIDTHS[i]))
    engine, data = sample(row, points, backend)
    for a, (p, q) in enumerate(zip(labels, labels[1:])):
        block = data[32*a:32*(a+1)]
        if block[0] != pulse(p) or block[1] != word(FACE, WIDTH):
            raise AssertionError(("launch", a, p))
        if block[2:30].index("0") != DELAY[p] or block[30] != word(MESSAGES[p], 38):
            raise AssertionError(("message", a, p))
        if block[31] != word(PHASES[q], WIDTHS[q]):
            raise AssertionError(("return", a, q))
    if future and data[-1] != future:
        raise AssertionError("continuation")
    return engine, t, tuple(labels)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("spins", type=int, nargs="*", default=[0])
    args = parser.parse_args()
    for phase in range(16):
        name, ticks, path = replay(phase, args.spins)
        print(f"{ticks:7}  " + " → ".join(map(str, path)))
    print(name)
