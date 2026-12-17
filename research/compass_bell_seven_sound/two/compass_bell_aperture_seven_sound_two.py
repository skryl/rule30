"""Two consecutive lows at one site, or two neighboring lows at one tick."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, contact, install
from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import PLATE, date
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

ECHO = 0x156D
TWO = 0x15D7
ACTIVE = (3, 5, 9, 11)


class Record(NamedTuple):
    face: int | None
    triple: int | None
    echo: int | None
    inlet: int | None
    pair: int | None
    two: int | None


def step(row):
    return (row << 1) ^ (row | (row >> 1))


def trace(row, origin, start, stop):
    """Separate first occurrences, read directly from the packed orbit."""
    if start < 0 or row < 0 or stop < start or origin < stop-start+32:
        raise ValueError("need the full past light cone")
    result = [None]*6
    old_e = old_w = None
    for t in range(start, stop+1):
        p = t % 13
        east = (row >> (origin-8)) & 7
        west = (row >> (origin-32)) & 7
        e = (east >> 1) & 1
        w = (west >> 1) & 1
        alarms = ((row >> (origin-3)) & 15 == BREAK, east == 0,
                  old_e == e == 0, west >> 1 == 2, west & 3 == 0,
                  old_w == w == 0)
        for k, alarm in enumerate(alarms):
            if result[k] is None and alarm:
                result[k] = t
        if result[2] is None and e != (ECHO >> p) & 1:
            raise AssertionError(("echo phase", t))
        if result[5] is None:
            if w != (TWO >> p) & 1:
                raise AssertionError(("two phase", t))
            if alarms[3] != (p in ACTIVE and west >> 2 == 1):
                raise AssertionError(("inlet phase", t))
        row = step(row)
        old_e, old_w = e, w
    return Record(*result)


def check(found, hit, due):
    times = (due, due+12, due+13, due+97, due+98, due+98)
    expected = Record(*times) if hit else Record(*([None]*6))
    if found != expected:
        raise AssertionError((found, expected))
    return found


def replay(m, bit=1, guard=None):
    """Ordinary guard layout from time zero, with the generated Queue write."""
    guard = m if guard is None else guard
    due = contact(m)+12
    stop = due+128
    periods = stop//533+2
    row = install(m, bit, guard, periods)
    return check(trace(row, 533*periods-1, 0, stop), bit and m <= guard, due)


def from_contact(t, j, bit, suffix):
    """Synthetic Shell contact. The eastern suffix is arbitrary."""
    if bit not in (0, 1) or suffix < 0:
        raise ValueError("bad contact data")
    due = date(t, j)
    stop = due+128
    origin = stop-t+33
    edge = origin+41*(t+7+13*j)
    wall = sum(((COLUMNS[i % 533] >> 6) & 1) << (edge-i)
               for i in range(edge+1))
    row = wall | ((PLATE | (bit << 32) | (suffix << 33)) << (edge+1))
    return check(trace(row, origin, t, stop), bit, due)


def cone():
    """Exhaust the six free bits in the phase-eleven echo proof."""
    for z in range(64):
        row = 0x568746 | (z << 23)
        for k in range(15):
            expected = 0 if k == 14 else (ECHO >> ((11+k) % 13)) & 1
            if (row >> 14) & 1 != expected:
                raise AssertionError((z, k))
            if k == 13 and (row >> 13) & 7:
                raise AssertionError(("triple", z))
            row = step(row)
    return 64


def listen(east, stop):
    """Ready west, arbitrary finite east. Return the first request time."""
    if min(east, stop) < 0:
        raise ValueError("negative field")
    origin = stop+1
    wall = sum((COLUMNS[(31+i) % 533] & 1) << (origin-i)
               for i in range(origin+1))
    row = wall | (east << (origin+1))
    for t in range(stop+1):
        w = (row >> origin) & 1
        if w != (TWO >> (t % 13)) & 1:
            raise AssertionError(("phase", t))
        nxt = step(row)
        double = w == 0 and (nxt >> origin) & 1 == 0
        request = t % 13 in ACTIVE and (row >> (origin+1)) & 1 == 1
        if double != request:
            raise AssertionError(("request", t))
        if double:
            return t
        row = nxt
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--bit", type=int, default=1)
    parser.add_argument("--guard", type=int)
    print(replay(**vars(parser.parse_args())))
