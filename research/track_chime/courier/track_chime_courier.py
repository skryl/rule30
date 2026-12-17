"""Replay short segments of an unbounded westbound one-cell Rule 30 relay."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import MARK, SITE
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, tape, turn
from research.track_chime.gate.track_chime_gate import controls

SLOW = 391
Q = 73400320
DELAY = 5387607416571457
PINS = (88, 488, 889, 1290, 1687, 2086, 2487, 2888, 3285)


def period(pads):
    return 64360+187560*pads


def approach(target, backend):
    face, edges = controls()
    return preload(target, len(edges), edges, backend)+face


def skew(target, backend):
    """The modified two-spin command moves 159 cells east in 18,454 ticks."""
    n = 1464
    y = target
    for _ in range(2):
        y = preload(y, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
    material = preload(supply(y, backend), TICKS, clock(), backend)
    dist, date = 1736+9*n, 1500+10*n
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(material+word(FACE, WIDTH)[:-2], date, rim, backend)
    return load(west+panel(n), backend)


@lru_cache(maxsize=3)
def prepare(hops, pads, backend):
    result = approach(tape((4,)*7, "", backend), backend)
    for _ in range(hops):
        control = tape((9, 131)+(24,)*(10*pads), result, backend)
        result = approach(skew(control, backend), backend)
    if len(result) != 642+7*17036+hops*(period(pads)+1):
        raise AssertionError("geometry")
    return result


def replay(b, hops=1, pads=0, east="", backend="auto"):
    """Exercise the direct port, every relay label and two subsequent alarm slots."""
    if b not in (0, 1) or hops < 0 or pads < 0:
        raise ValueError("expected a bit and nonnegative hop and padding counts")
    west = prepare(hops, pads, backend)
    start = 160+hops
    row = Row(west+"0110"+str(b)+east, start-len(west))
    t, p, points, expected = 0, start, [], []

    def check(tick, pos, bits):
        points.append((tick, pos, len(bits)))
        expected.append(bits)

    for j in range(hops+1):
        check(t, p, "0110"+str(b))
        i = 4 if b else 10
        check(t+482, p-160, word(PHASES[i], WIDTHS[i]))
        if j == hops:
            break
        p -= 1
        t += 482
        for k, duration in ((2, 18454), (9, 17466), (131, 27958))+((24, 18756),)*(10*pads):
            i = turn(k, i)
            t += duration
            check(t, p, word(PHASES[i], WIDTHS[i]))
    if p != 160 or t != period(pads)*hops:
        raise AssertionError("port alignment")
    t += 482
    # The probe set is checked explicitly. The far guard is proved in Lean.
    indices = tuple(range(7))+PINS
    probes = [(t+36181+68144*n+j, SITE, 1) for n in range(2) for j in indices]
    engine, data = sample(row, points+probes, backend)
    for point, output, wanted in zip(points, data, expected):
        if output != wanted:
            raise AssertionError((point, output, wanted))
    rest = "".join(data[len(points):])
    hits = tuple(n for n in range(2) if rest[16*n:16*(n+1)] == MARK+"1"*9)
    if hits != ((0, 1) if b else ()):
        raise AssertionError(("terminal probes", hits))
    return engine, t, hits


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--hops", type=int, default=1)
    cli.add_argument("--pads", type=int, default=0)
    args = cli.parse_args()
    print("synchronized period", period(SLOW), "ticks")
    for b in (0, 1):
        engine, t, hits = replay(b, args.hops, args.pads)
        print(engine, "input", b, "station entered", t, "matched probe groups", hits)
