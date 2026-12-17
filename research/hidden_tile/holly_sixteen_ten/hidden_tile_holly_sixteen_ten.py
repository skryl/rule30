"""Replay a ten-state stationary Rule 30 return on the sixteen-phase register."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS, evolve, west
from research.hidden_tile.holly_sixteen_pass.hidden_tile_holly_sixteen_pass import DELAY, panel
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = 13263
SENSOR = -749
BEAT = 1343
DEPTH = 1070
DIST = 895 + 9*DEPTH
DATE = 805 + 10*DEPTH
KEY = (15, 6, 14, 11, 4, 0, 2, 12, 1, 5)
ARRIVE = (0, 9, 2, 3, 6, 1, 4, 8, 7, 5)
MESSAGE = (204171467887, 75704951295, 204869703873, 93540074073, 268379993857, 65599407423, 101621736221, 38297575133, 22599769213, 60606203545)
FACE = 0x2b51fac1f91df61897578cb07e48ac13460aedd356f3f9841a60a785a0515fedc112c7b20f4b531fbb5d6cecc39a58a1c9ffecb2031e2f3355e9028d85243d9be4d6de3d765c0d2a8f4f1118ff53c2efd2b1a04a714906a47e292d0aa74e920c33d1605fad9d52402251806b41e36c116832e6c893fb5d60ca2a4af9908
TAPS = (2, 1, 10, 7, 15, 8, 13, 14, 4, 3)
QUAD_CONTROLS = ((414357, 6033738), (82665, 6969955), (485784, 2110941))
FIRST_SPINS = (1089882, 1358028, 5042842, SPIN, 3659992)


def packet(i):
    return word(PHASES[KEY[i]], WIDTHS[KEY[i]])


@lru_cache(maxsize=1)
def clock():
    z = FACE | (2 << 1006)
    pairs = []
    for _ in range(804):
        pairs.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    return tuple(pairs)


@lru_cache(maxsize=12)
def turn(future="", backend="auto", *, command=438662, first_spin=SPIN):
    """Preload one return. Alternate first spins apply on active tag visits."""
    quad = (command, first_spin) in QUAD_CONTROLS
    if not quad and command not in (438662, 512408, 338578, 120366, 228333):
        raise ValueError("unknown landing command")
    if not quad and first_spin != SPIN and (command != 120366 or first_spin not in FIRST_SPINS):
        raise ValueError("unknown first spin for this command")
    pairs = tuple(evolve(SPIN, t) & 3 for t in range(16))
    y = future
    for _ in range(17):
        y = preload(y, 16, pairs, backend) + word(SPIN, 23)
    first_pairs = tuple(evolve(first_spin, t) & 3 for t in range(16))
    y = preload(y, 16, first_pairs, backend) + word(first_spin, 23)
    y = load((command,), y, backend)
    y = preload(y, 804, clock(), backend)
    rim = tuple(stock(11+11*t-DIST-2) + 2*stock(11+11*t-DIST-1) for t in range(101))
    y = preload(y + word(FACE, 1006)[:1004], DATE, rim, backend)
    y = west(0, y + panel(DEPTH), backend)
    if len(y) != PERIOD+len(future):
        raise AssertionError("control length")
    return y


def replay(i, turns=1, *, backend="auto", right="0"):
    if i not in range(10) or turns < 1:
        raise ValueError("expected a state from 0 to 9 and a positive number of returns")
    y = ""
    for _ in range(turns):
        y = turn(y, backend)
    row = Row(y+packet(i), -len(y), right=right)
    points, expected, states = [], [], []
    for k in range(turns+1):
        t = PERIOD*k
        states.append(i)
        points.extend(((t, 0, len(packet(i))), (t, 9, 4)))
        expected.extend((packet(i), word(TAPS[i], 4)))
        if k == turns:
            break
        for m in range(DELAY[KEY[i]]+1):
            points.append((t+1458+10*DEPTH+9*m, DEPTH-736+11*m, 1))
            expected.append("1" if m < DELAY[KEY[i]] else "0")
        points.append((t+PERIOD-301, 132, 38))
        expected.append(word(MESSAGE[i], 38))
        i = ARRIVE[i]
    actual, values = sample(row, points, backend)
    for j, (a, b) in enumerate(zip(values, expected, strict=True)):
        if a != b:
            raise AssertionError((points[j], a, b))
    return actual, tuple(states)


def trace(i, *, backend="auto", right="0"):
    """Return every sensor bit of one turn on a chosen finite cone."""
    if i not in range(10):
        raise ValueError("expected a state from 0 to 9")
    y = turn("", backend)
    row = Row(y+packet(i), -len(y), right=right)
    _, bits = sample(row, [(t, SENSOR, 1) for t in range(PERIOD)], backend)
    return "".join(bits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=1)
    args = parser.parse_args()
    print("state    four-cell readings at sites 9, 10, 11, 12")
    try:
        for i in range(10):
            actual, states = replay(i, args.turns)
            print(f"{i:5d}    " + " → ".join(word(TAPS[j], 4) for j in states))
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
