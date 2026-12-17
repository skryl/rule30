"""One fixed-site guarded Holly Four return under raw Rule 30."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay.sixteen.tag_relay_sixteen import DELAY, PATCH, GUARD
from research.tag_relay.sixteen_return.tag_relay_sixteen_land import ARRIVE, supply
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import FACE, WIDTH, TICKS, MESSAGES, clock

PERIOD = 7434


@lru_cache(maxsize=8)
def west(target="", spins=0, backend="auto"):
    """One shared western program, independent of which of 16 phases is present."""
    if spins < 0:
        raise ValueError("expected a nonnegative number of spins")
    n = 524+6*spins
    dist, date = 1133+9*n, 974+10*n
    future = load((431285,)*spins, target, backend) if spins else target
    tail = preload(supply(future, backend), TICKS, clock(), backend)
    rim = tuple(stock(612+11*t-dist-2)+2*stock(612+11*t-dist-1) for t in range(101))
    start = preload(tail+word(FACE, WIDTH)[:-2], date, rim, backend)
    plate = "".join(str(stock(612+j)) for j in range(-dist-2, -64))
    data = start+plate+PATCH
    if len(data) != PERIOD+73*spins+len(target):
        raise AssertionError(len(data))
    return data


def board(i, target="", spins=0, *, left="0", right="0", backend="auto"):
    """After the shared guard ends at site 816, the eastern tail is arbitrary."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    future = west(target, spins, backend)
    packet = words()[0][i].ljust(30, "0")
    data = future+(packet+GUARD).ljust(817, "0")
    return Row(data, -len(future), left, right)


def digits(bits):
    return int("".join(bits[j] for j in (0, 6, 18, 25)), 2)


def replay(i, target="", spins=0, *, left="0", right="0", backend="auto"):
    """Witness the launch, collector, message, shell and four returned digits."""
    row = board(i, target, spins, left=left, right=right, backend=backend)
    n = 524+6*spins
    date = 974+10*n
    t = PERIOD+73*spins
    landed = (ARRIVE[i]+spins) % 16
    shell = words()[0][landed]
    windows = [(1, 1, 26), (date, n-159-WIDTH, WIDTH)]
    windows += [(date+9*k, n-159+11*k, 1) for k in range(20)]
    windows += [(date+TICKS, n-415, 38), (t, -len(target), len(target)+len(shell)), (t+1, 1, 26)]
    actual, values = sample(row, windows, backend)
    if digits(values[0]) != words()[1][i] or values[1] != word(FACE, WIDTH):
        raise AssertionError(("launch", i))
    if values[2:22].index("0") != DELAY[i]:
        raise AssertionError(("arrival", i))
    if values[-3] != word(MESSAGES[i], 38):
        raise AssertionError(("message", i))
    if values[-2] != target+shell or digits(values[-1]) != words()[1][landed]:
        raise AssertionError(("return", i, values[-2:]))
    return actual, digits(values[0]), DELAY[i], landed, digits(values[-1])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--spins", type=int, default=0)
    args = parser.parse_args()
    print("phase  input  delay  returned  output")
    for i in range(16):
        _, a, d, j, v = replay(i, spins=args.spins)
        print(f"{i:5}  {a:04b}  {d:5}  {j:8}  {v:04b}")
