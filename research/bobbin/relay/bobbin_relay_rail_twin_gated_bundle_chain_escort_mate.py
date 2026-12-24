"""Two independent read-only paths and co-located pulse recognition.

`check` verifies arithmetic on full-size straight sections, using a
synthetic program. Only `replay` evolves Rule 30, on a reduced example
with the real guard, trigger pins, split, blind steps and shared high.
"""

from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell import (
    GATE, LANES, PIN, View, data, film, lit, marker, plus, site, wall,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch import jump
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Leg(NamedTuple):
    first: View
    again: View
    exit: View
    back: View


class Table(NamedTuple):
    out: View
    lanes: tuple[int, ...]
    paths: tuple[Leg, ...]


class Layout(NamedTuple):
    scale: int
    pitch: int
    period: int
    load: int
    gear: int


def layout(d):
    if d <= 0:
        raise ValueError("expected a positive dimension")
    t = 50000*d*(d+1)
    pitch = 42*64*t
    return Layout(t, pitch, pitch*d, pitch*(d+1), 42*64*(d+1))


def path(h, tag, weight, pace, gear):
    return Leg(wall(weight+pace+tag-h, -gear), wall(weight+pace, -gear),
               wall(pace-tag, -gear), wall(pace, -gear))


def table(d, side):
    t, _, period, load, gear = layout(d)
    e = d+1 if side else 1
    paths = tuple(path(h, (40 if side else 20)+h, 64*t*e,
                       gear-64*e*h, gear) for h in LANES)
    return Table(wall(period if side else 0, load), LANES, paths)


def small(side):
    """One lane, abbreviated phases, same decision table."""
    return Table(wall(2 if side else 0, 4), (1,),
                 (path(1, 0, 1+int(side), 3-int(side), 4),))


def decide(tab, mode, high):
    """Integer modes 0, 1..N, N+1..2N and 2N+1..3N."""
    n = len(tab.lanes)
    if mode == 0:
        if high:
            return 1, jump(GATE, plus(PIN, wall(tab.lanes[0])))
        return 0, tab.out
    if not 1 <= mode <= 3*n:
        raise ValueError("unknown mode")
    region, i = divmod(mode-1, n)
    leg = tab.paths[i]
    if region == 0:
        if high:
            return mode+n, leg.first
        if i+1 == n:
            return mode, wall(1)
        return mode+1, wall(tab.lanes[i+1]-tab.lanes[i])
    if region == 1:
        return (mode+n, leg.exit) if high else (mode, leg.again)
    return mode, leg.back


def outgoing(tab, start, read):
    """One arm. Only local samples are passed to the table."""
    n = len(tab.lanes)
    mode, p = 0, plus(start, jump(PIN, GATE))
    while True:
        if mode == 0:
            high = read(site(p)) != "11"
        elif mode <= 2*n:
            high = read(lit(p)) == "1"
        else:
            yield p
            high = False
        mode, delta = decide(tab, mode, high)
        p = plus(p, delta)


def contact(left, right):
    """The scheduler merges arrivals. Only a coincidence is visible."""
    x, y = next(left), next(right)
    while x != y:
        if x.time <= y.time:
            x = next(left)
        else:
            y = next(right)
    return x


def visits(tables, read):
    p = PIN
    while True:
        stop = read(lit(p)) == "1"
        yield p, stop
        if stop:
            break
        p = contact(*(outgoing(t, p, read) for t in tables))


def decode(d, frame):
    """Test oracle for the frame relative to the periodic program."""
    t, pitch, period, _, gear = layout(d)
    frame %= period
    z = frame % (64*t)
    if z < 64:
        return frame//pitch, False, z, 0
    tag = z % 64
    side = tag >= 40
    h = tag-(40 if side else 20)
    if h not in LANES:
        raise ValueError("not a scheduled marker")
    e = d+1 if side else 1
    pace = gear-64*e*h
    m = z//pace
    r = frame-(64*t*e+pace)*m-tag
    return (r % period)//pitch, side, h, m


def repeat(p, stride, n):
    if n < 0:
        raise ValueError("negative number of steps")
    return plus(p, View(stride.time*n, stride.rays*n))


def check(d, j, a, b):
    """Check one whole pair of real-size routes on synthetic sensor data.

    Skip the interiors of long constant runs arithmetically. The scale
    and proposed meeting count are available only in this test oracle.
    """
    if j < 0:
        raise ValueError("negative argument")
    scale, pitch, period, load, gear = layout(d)
    q, r = divmod(j, d)
    n = a*q+b
    h, w = marker(d, r, a, b)
    count = scale*n-w
    target = plus(PIN, wall(load*n-pitch*j, load*(j-n)))
    if decode(d, load*n) != (n%d, False, 0, 0):
        raise RuntimeError("incorrect new label")
    near = []
    for side in (False, True):
        tab = table(d, side)
        step = decide(tab, 0, False)[1]
        p = repeat(GATE, step, j)
        f = period*j if side else 0
        if p != plus(GATE, wall(f, load*j)):
            raise RuntimeError("wrong contact")
        mode, delta = decide(tab, 0, True)
        p = plus(p, delta)
        for x in LANES:
            if (decode(d, pitch*j+f+x) != (r, False, x, 0) or
                    p != plus(PIN, wall(f+x, load*j))):
                raise RuntimeError("wrong command phase")
            mode, delta = decide(tab, mode, x == h)
            p = plus(p, delta)
            if x == h:
                break
        wait = decide(tab, mode, False)[1]
        for m in {1, max(1, w-1), w}:
            z = repeat(p, wait, m-1)
            frame, rem = divmod(z.rays-PIN.rays, 543348)
            if (rem or z != plus(PIN, wall(frame, load*j-gear*m)) or
                    decode(d, pitch*j+frame) != (r, side, h, m)):
                raise RuntimeError("wrong marker phase")
        mode, leave = decide(tab, mode, True)
        p = plus(repeat(p, wait, w-1), leave)
        back = decide(tab, mode, False)[1]
        p = repeat(p, back, count-1)
        if p != target or mode <= 2*len(LANES):
            raise RuntimeError("missed next command pin")
        near.append(plus(p, back))
    if near[0] == near[1]:
        raise RuntimeError("two common pulses")
    return n, w, count, target


def fixture():
    """Reduced frame economics. No full-scale command fits this bank."""
    row = Row(data(4), 408, film(3, (0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1)))
    expected = {lit(PIN): "0", site(GATE): "11"}
    for r in (0, 2):
        expected[site(plus(wall(r, 4), GATE))] = "01"
        expected[lit(plus(PIN, wall(r+1, 4)))] = "1"
        expected[lit(plus(PIN, wall(r+4)))] = "1"
    for r in (7, 8, 10):
        expected[lit(plus(PIN, wall(r, -8 if r == 10 else -4)))] = "1"
    return row, expected


def replay(backend="auto"):
    row, expected = fixture()
    windows = sorted(expected)
    name, bits = sample(row, windows, backend)
    found = dict(zip(windows, bits))
    if found != expected:
        raise RuntimeError(f"unexpected sample {found}")
    seen = set()

    def read(cell):
        seen.add(cell)
        return found[cell]

    visits_on_row = list(visits((small(False), small(True)), read))
    last = plus(PIN, wall(10, -8))
    if visits_on_row != [(PIN, False), (last, True)]:
        raise RuntimeError("incorrect restart or stop")
    if set(found)-seen != {lit(plus(PIN, wall(k, -4))) for k in (7, 8)}:
        raise RuntimeError("blind pulses were consulted")
    return name, windows[-1][0], bits


if __name__ == "__main__":
    print(replay())
