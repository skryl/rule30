"""A generated Rule 30 bit selects one of two arbitrary register updates."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_cross_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load as launch
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE as LIFT, supply as leave
from research.tag_relay_apex.bridge import tag_relay_sixteen_switch as switch

ENCODE = (0, 3, 10, 8, 11, 9, 15, 12)
LAND = (6423,) + (431285,)*16
ARRIVE = (
    (5, 5, 1, 7, 13, 1, 7, 5, 3, 11, 1, 13, 9, 5, 9, 15),
    (12, 12, 0, 0, 14, 14, 14, 10, 10, 2, 14, 8, 6, 0, 0, 4),
)
PERIOD, AT, SITE, GAP = 541959, 440031, 42512, 43662
FIFO = tuple((ENCODE[m//2], ENCODE[m//2+4]) for m in range(8))


def compile(table):
    """Map an 8-by-2 table of Apex phases onto the sixteen Four labels."""
    table = tuple(tuple(pair) for pair in table)
    if len(table) != 8 or any(len(p) != 2 or any(t not in range(16) for t in p)
                              for p in table):
        raise ValueError("expected eight pairs of phases in 0..15")
    result = [None]*16
    for phase, p in zip(ENCODE, table):
        for bit, out in enumerate(p):
            result[ARRIVE[bit][phase]] = LIFT.index(out)
    return switch.compile(result)


def replay_landing(i, bit, target="", *, right="0", backend="auto"):
    """Change just the first message cell and check the complete handoff."""
    if i not in range(16) or bit not in (0, 1):
        raise ValueError("expected an Apex phase and one bit")
    prefix = load(LAND, target, backend)
    row = Row(prefix+word(MESSAGES[i], 38), -len(prefix), right=right)
    label = ARRIVE[bit][i]
    expect = target+words()[0][label]
    flip = (0, 0) if bit != MESSAGES[i] & 1 else None
    actual, (got,) = sample(row, [(221, -102-len(target), len(expect))], backend, flip=flip)
    if got != expect:
        raise AssertionError((i, bit, got, expect))
    return actual, label


def supply(tables, future="", backend="auto"):
    """Compile finite western commands without reading data or edits."""
    dist, date = 1736+9*GAP, 1500+10*GAP
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    y = future
    for table in reversed(tuple(tables)):
        y = switch.supply(compile(table), leave(y, backend), backend)
        y = preload(load(LAND, y, backend), TICKS, clock(), backend)
        y = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
        y = launch(y+panel(GAP), backend)
    return y


@dataclass(frozen=True)
class Reading:
    backend: str
    samples: tuple
    final: int
    duration: int


def replay(m, tables, future="", *, flips=(), left="0", right="0", backend="auto"):
    """Sample one light cone, flipping the pin after specified visit readings."""
    tables = tuple(tuple(tuple(p) for p in table) for table in tables)
    if m not in range(8) or not tables:
        raise ValueError("expected a mark in 0..7 and at least one pair table")
    flips = set(flips)
    if any(n not in range(len(tables)) for n in flips):
        raise ValueError("invalid visit number")
    y = supply(tables, future, backend)
    i = ENCODE[m]
    row = Row(y+word(PHASES[i], WIDTHS[i]), -len(y), left, right)
    if row.start != -len(tables)*PERIOD-len(future):
        raise AssertionError(("initial width", row.start))
    windows, expected, changes = [], [], []
    for n, table in enumerate(tables):
        mark = ENCODE.index(i)
        tick = n*PERIOD+AT
        windows.append((tick, SITE, 38))
        expected.append(word(MESSAGES[i], 38))
        bit = MESSAGES[i] & 1
        if n in flips:
            changes.append((tick, SITE))
            bit ^= 1
        k = ARRIVE[bit][i]
        shell = words()[0][k]
        windows.append((tick+221, SITE-102, len(shell)))
        expected.append(shell)
        i = table[mark][bit]
        end = future if n+1 == len(tables) else ""
        windows.append(((n+1)*PERIOD, -len(end), len(end)+WIDTHS[i]))
        expected.append(end+word(PHASES[i], WIDTHS[i]))
    actual, got = sample(row, windows, backend, flips=changes)
    if got != expected:
        j = next(j for j in range(len(got)) if got[j] != expected[j])
        raise AssertionError((windows[j], got[j], expected[j]))
    return Reading(actual, tuple(int(s[0]) for s in got[::3]), i, PERIOD*len(tables))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("mark", type=int, choices=range(8))
    cli.add_argument("--visits", type=int, default=1)
    cli.add_argument("--flip", type=int, nargs="*", default=[])
    args = cli.parse_args()
    print(replay(args.mark, (FIFO,)*args.visits, "010011", flips=args.flip))
