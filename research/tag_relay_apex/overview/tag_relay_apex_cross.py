"""Convert all 16 unguarded Holly phases to Four shells at the same site."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.general.orbits.orbits import sample
from research.tag_relay_apex.overview.tag_relay_apex_cross_land import ARRIVE, supply
from research.tag_relay_apex.overview.tag_relay_apex_cross_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import DELAY, panel, point
from research.tag_relay_apex.launch.tag_relay_apex_launch import START, pulse, seed
from research.tag_relay.sixteen_return.tag_relay_sixteen_return import digits

PERIOD = 15871


@lru_cache(maxsize=8)
def target(future="", spins=0, backend="auto"):
    """The launch target depends on the continuation and the distance only."""
    if spins < 0:
        raise ValueError("spins must be nonnegative")
    n = 1229+6*spins
    dist, date = 1736+9*n, 1500+10*n
    y = load((431285,)*spins, future, backend) if spins else future
    tail = preload(supply(y, backend), TICKS, clock(), backend)
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    start = preload(tail+word(FACE, WIDTH)[:-2], date, rim, backend)
    return start+panel(n)


def board(i, future="", spins=0, *, left="0", right="0", backend="auto"):
    return seed(i, target(future, spins, backend), left, right, backend)


def replay(i, future="", spins=0, *, left="0", right="0", backend="auto"):
    """Read the pulse, receiver front, message, new store and all future bits."""
    row = board(i, future, spins, left=left, right=right, backend=backend)
    n = 1229+6*spins
    date, site = point(n, 0)
    t = PERIOD+73*spins
    if row.start != -t-len(future):
        raise AssertionError(("patch geometry", row.start, t))
    label = (ARRIVE[i]+spins) % 16
    shell = words()[0][label]
    windows = [(662, START, 400), (date, site-WIDTH, WIDTH)]
    windows.extend((*point(n, k), 1) for k in range(28))
    windows += [(date+TICKS, n-1150, 38), (t, -len(future), len(future)+len(shell)),
                (t+1, 1, 26)]
    engine, data = sample(row, windows, backend)
    if data[0] != pulse(i) or data[1] != word(FACE, WIDTH):
        raise AssertionError(("launch", i))
    if data[2:30].index("0") != DELAY[i]:
        raise AssertionError(("delay", i))
    if data[-3] != word(MESSAGES[i], 38):
        raise AssertionError(("message", i))
    output = digits(data[-1])
    if data[-2] != future+shell or output != words()[1][label]:
        raise AssertionError(("return", i))
    return engine, DELAY[i], label, output


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--spins", type=int, default=0)
    args = parser.parse_args()
    print("phase  delay  new phase   bits")
    for phase in range(16):
        name, d, j, v = replay(phase, spins=args.spins)
        print(f"{phase:5}  {d:5}  {j:9}   {v:04b}")
    print(name)
