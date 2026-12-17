"""Write two independent Rule 30 cells per visit and reread all four bits."""

from argparse import ArgumentParser

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_cross_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load as launch, TAPS, VALUES
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE as LIFT, supply as leave
from research.tag_relay_apex.bridge import tag_relay_sixteen_switch as switch

ENCODE = (7, 10, 8, 12)
LAND = (450164, 481359)+(431285,)*17
ARRIVE = (
    12, 1, 2, 13, 2, 1, 6, 1, 12, 7, 6, 15, 14, 3, 4, 13,
    12, 15, 10, 15, 14, 15, 12, 15, 2, 7, 12, 11, 12, 1, 6, 9,
    8, 3, 2, 5, 4, 5, 6, 9, 14, 7, 10, 15, 10, 15, 10, 15,
    0, 11, 4, 13, 2, 7, 12, 11, 10, 1, 10, 11, 10, 1, 10, 9,
)
PERIOD, AT, SITE, GAP = 542105, 440164, 42518, 43674
PUT = tuple(ENCODE[b] for a in range(4) for b in range(4))
STORE = tuple(VALUES.index(a+4*b) for a in range(4) for b in range(4))


def ink(i):
    return evolve((MESSAGES[i] << 19) | LAND[0], 13) % (1 << 31)


def sense(i):
    return (ink(i) & 1) + ((ink(i) >> 4) & 2)


def changes(i, b, t, j):
    return [(t, j+5*r) for r in range(2) if (sense(i) ^ b) >> r & 1]


def compile(table):
    """One output for each old pair and newly sampled pair."""
    table = tuple(table)
    if len(table) != 16 or any(v not in range(16) for v in table):
        raise ValueError("expected sixteen Apex outputs")
    result = [None]*16
    for a, i in enumerate(ENCODE):
        for b in range(4):
            result[ARRIVE[4*i+b]] = LIFT.index(table[4*a+b])
    return switch.compile(result)


def replay_landing(i, b, target="", *, right="0", backend="auto"):
    if i not in range(16) or b not in range(4):
        raise ValueError("expected a phase in 0..15 and a pair in 0..3")
    prefix = load(LAND, target, backend)
    row = Row(prefix+word(MESSAGES[i], 38), -len(prefix), right=right)
    label = ARRIVE[4*i+b]
    expect = target+words()[0][label]
    windows = [(13, -6, 31), (247, -114-len(target), len(expect))]
    actual, (pins, got) = sample(row, windows, backend, flips=changes(i, b, 13, -6))
    if pins != word(ink(i), 31) or got != expect:
        raise AssertionError((i, b, pins, got, expect))
    return actual, label


def supply(table, future, backend="auto"):
    """One western block, built before choosing the seed phase or either edit."""
    y = switch.supply(compile(table), leave(future, backend), backend)
    y = preload(load(LAND, y, backend), TICKS, clock(), backend)
    dist, date = 1736+9*GAP, 1500+10*GAP
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    y = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
    return launch(y+panel(GAP), backend)


def replay(m, a, b, *, left="0", right="0", backend="auto"):
    """Admit a, then b, then read the four sites of the next launch."""
    if any(v not in range(4) for v in (m, a, b)):
        raise ValueError("expected pairs in 0..3")
    y = supply(PUT, supply(STORE, launch("", backend), backend), backend)
    i = ENCODE[m]
    row = Row(y+word(PHASES[i], WIDTHS[i]), -len(y), left, right)
    windows, expected, flips = [], [], []
    for n, (d, f) in enumerate(((a, PUT), (b, STORE))):
        t = AT+n*PERIOD
        windows.append((t, SITE, 31))
        expected.append(word(ink(i), 31))
        flips.extend(changes(i, d, t, SITE))
        i = f[4*ENCODE.index(i)+d]
        windows.append(((n+1)*PERIOD, 0, WIDTHS[i]))
        expected.append(word(PHASES[i], WIDTHS[i]))
    windows.extend((2*PERIOD+662, -645+t, 1) for t in TAPS)
    expected.extend(word(a+4*b, 4))
    name, got = sample(row, windows, backend, flips=flips)
    if got != expected:
        j = next(j for j in range(len(got)) if got[j] != expected[j])
        raise AssertionError((windows[j], got[j], expected[j]))
    return name, tuple(int(got[n][0])+2*int(got[n][5]) for n in (0, 2)), "".join(got[4:])


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    for arg in ("m", "a", "b"):
        cli.add_argument(arg, type=int, choices=range(4))
    opt = cli.parse_args()
    print(replay(opt.m, opt.a, opt.b))
