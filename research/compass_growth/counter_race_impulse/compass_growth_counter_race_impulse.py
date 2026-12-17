"""A two-counter reader whose first raw zero launches each later test.

Run the ordinary Rule 30 rays needed by the reader, including the inverse
preparation and the single-site erasure diagnostic. Check the distant
stationary detector separately by a finite set of five-cell prefixes.
"""

import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_bridge.compass_growth_counter_race_bridge import periodic
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse
from research.compass_growth.counter_race_grid.compass_growth_counter_race_grid import (
    BACK, D0, D1, D2, ENTER, GROW, STOP, TABLE, TAPS, Event, Watch, grid, parse, route,
)
from research.compass_growth.counter_race_march.compass_growth_counter_race_march import lower
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State


class Field(NamedTuple):
    low: int
    high: int
    row: int
    day: int
    target: int
    edges: tuple


class Echo(NamedTuple):
    tick: int
    site: int
    pc: int
    raw: int
    erased: int


class Trial(NamedTuple):
    events: tuple
    echoes: tuple
    through: int
    growth: int
    first: int | None


def padding(n):
    return 22*grid(n, n, n).y+1


def timer(n, i):
    return 2*padding(n)+4*(3**max(2*n, n+2)+3**i)


def horizon(b):
    return 286*b.y+858*b.u+26


@lru_cache(maxsize=8)
def eastern(n, j):
    """An exact restriction of the eastern input. No left index or verdict."""
    b = grid(n, n, j)
    base = 858*padding(n)
    day = 572*b.y+7
    high = base+286*b.y+11-day
    low = base-858*b.x-horizon(b)-2
    if not 0 <= low <= high:
        raise AssertionError("ray geometry")
    width = high-low+1
    edges = tuple(periodic(12+high+1+40*t, 2) for t in range(143))
    a, c = (sum((edges[t % 143] >> k & 1) << t for t in range(day)) for k in (0, 1))
    probe = Inverse(day, a, c)
    data = bytearray((width+7)//8)
    for k in reversed(range(width)):
        pad = 1 if k == width-1 else bit(12+low+k+40*day)
        data[k//8] |= probe.column(pad) << (k % 8)
    target = periodic(12+low+40*day, width) | (1 << (width-1))
    return Field(low, high, int.from_bytes(data, "little"), day, target, edges)


def tick(w, slow, value):
    """One instruction issue or one transit tick. No registers or dates."""
    pc, j, wait, rest = w
    if not wait:
        pc, wait, rest = route(pc, j == -1, value)
        if slow and D0 <= pc <= D2:
            wait += 286
        if pc == BACK:
            slow = False
    speed = (rest > 0)-(rest < 0)
    return Watch(pc, j+speed, wait-1, rest-speed), slow


def advance(words, t, center):
    """Return all possible next five-cell prefixes over unrestricted tails."""
    d = t % 2
    low = periodic(12+39*t+center-1-d, 1+d)
    return frozenset(step(low | (w << (1+d)) | (extra << (6+d))) & 31
                     for w in words for extra in range(2-d))


def front(t, center, words, until):
    """Skip repeated phase and prefix sets, preserving the physical position."""
    seen = {}
    while t < until:
        key = ((12+39*t+center) % 143, t % 2, words)
        if key in seen:
            period = t-seen[key]
            skip = (until-t)//period*period
            if skip:
                t, center = t+skip, center-skip//2
                continue
        else:
            seen[key] = t
        words = advance(words, t, center)
        center -= t % 2
        t += 1
    return center, words


@lru_cache(maxsize=1)
def check_timer():
    """Last 55 ticks of the isolated western timer in its original phase."""
    depth = 57
    row = lower(0, depth) | (periodic(12, 70) << depth)
    for t in range(56):
        if (row >> (depth-t-2)) & 15 == 12:
            raise AssertionError(("timer", t))
        row = step(row) if t < 55 else row
    if row & 65535 != periodic(10, 16) | (1 << 13):
        raise AssertionError("missing western guard")


def alarm(t, pin, launch, h):
    """Check the stationary 0011 using a set of cones, independently of the PC."""
    if launch != 7 or any(periodic(10+39*k, 4) == 12 for k in range(11)):
        raise AssertionError("launch or ether")
    check_timer()
    # Wait until close enough to the guard or the station to need raw tests.
    arrival = 2*(pin-1)+2*(t//2)
    u = min(858*h, arrival-26)
    c, words = front(t, pin-1, frozenset({launch}), u)
    if c < 13:
        raise AssertionError("early return")
    for s in range(u, u+56):
        if c <= 1:
            samples = {(periodic(10+39*s, c+2) | (w << (c+2))) & 15 for w in words}
            if 12 in samples:
                if samples != {12} or s+14 > 858*h+55:
                    raise AssertionError("uncertain alarm")
                return s
        if s == 858*h+55:
            if c <= 17:
                raise AssertionError("overlapping fields")
            return None
        words = advance(words, s, c)
        c -= s % 2
    raise AssertionError("missing alarm")


def observe(f, dock, start, through):
    """Read a single packed trajectory and check its erasure at the same events."""
    w, slow = Watch(ENTER, start), True
    row = f.row
    width = f.high-f.low+1
    mask = (1 << width)-1
    boundary = tuple(pair << width for pair in f.edges)
    events, echoes, growth = [], [], 0
    probe = None
    erased = None
    launch = None
    for t in range(through+1):
        def read(z, site):
            ray = site-t
            if ray > f.high:
                return bit(12+39*t+site)
            if ray < f.low:
                raise AssertionError(("missing ray", t, site))
            return z >> (ray-f.low) & 1

        if t == f.day:
            if row != f.target:
                raise AssertionError("initial field failed to restore")
            pin = f.high+t
            launch = sum(read(row, pin-1+k) << k for k in range(5))
            erased = row ^ (1 << (width-1))
            if erased != periodic(12+f.low+40*t, width):
                raise AssertionError("erasure left a discrepancy")
        if t == f.day+1:
            if (read(row, pin+1), read(erased, pin+1)) != (0, 1):
                raise AssertionError("first write")
        if probe is not None:
            if not read(row, probe):
                raise AssertionError(("missed write", t, probe))
            probe = None
        value = None
        if not w.wait and w.pc in TAPS:
            site = dock+w.j+TAPS[w.pc]
            value = read(row, site)
            if D0 <= w.pc <= D2:
                if value:
                    if erased is None or read(erased, site):
                        raise AssertionError(("unexpected terminal bit", t, site))
                    echoes.append(Echo(t, site, w.pc, value, read(erased, site)))
                else:
                    probe = site+1
        v, first = tick(w, slow, value)
        if t == f.day:
            alt, flag = tick(w, slow, read(erased, pin))
            if (site, w.pc, v.pc, first, alt.pc, flag) != (pin, D0, BACK, False, D1, True):
                raise AssertionError("unchanged launch decision")
        if w.pc == GROW:
            growth += 1
        elif not w.wait and w.pc != STOP:
            events.append(Event(t, w, value, v.pc))
        w, slow = v, first
        edge = boundary[t % 143]
        row = step(row | edge) & mask
        if erased is not None:
            erased = step(erased | edge) & mask
    if launch is None:
        raise ValueError("observation stops before contact")
    return tuple(events), tuple(echoes), growth, launch


@lru_cache(maxsize=8)
def replay(b):
    f = eastern(b.n, b.j)
    start = 858*b.x
    through = horizon(b)
    events, echoes, growth, launch = observe(f, 858*padding(b.n)-start, start, through)
    first = alarm(f.day, f.high+f.day, launch, timer(b.n, b.i))
    # Independent verification only after both physical observations.
    state = State(ENTER, b.x, b.y)
    for e in events:
        after = state.step(TABLE)
        if (e.w.pc, e.next_pc) != (state.pc, after.pc):
            raise AssertionError(("instruction", e, state, after))
        state = after
    for _ in range(growth):
        if state.pc != GROW:
            raise AssertionError(("unexpected growth", state))
        state = state.step(TABLE)
    length = 2*padding(b.n)+4*(b.y//3)
    if state.pc != (STOP if b.j <= b.i else GROW):
        raise AssertionError("terminal state")
    if first != (858*length+26 if state.pc == STOP else None):
        raise AssertionError("detector")
    return Trial(events, echoes, through, growth, first)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="binary word, split into halves")
    board = parse(parser.parse_args().word)
    trial = replay(board)
    print("X", board.x, "Y", board.y)
    for e in trial.echoes:
        print(e)
    print("decision", trial.events[-1].tick+1, "growth steps observed", trial.growth)
    print("reader through", trial.through, "stationary 0011", trial.first)
