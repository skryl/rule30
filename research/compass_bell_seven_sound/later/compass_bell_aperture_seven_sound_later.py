"""One later receiver date for several distinct generated launch times.

The calendar checks actual tag histories. The tap and compensation
calculations use small Rule 30 orbits. Lean verifies the full installations.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import PLATE, date
from research.compass_bell_seven_sound.envelope.compass_bell_aperture_seven_sound_envelope import calibration, check
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step, trace
from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.sparse_tag.sparse_tag import PROGRAM
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.tide.watch_head_canal_tide import raw, target


class Entry(NamedTuple):
    launch: int
    read: int
    stop: int
    end: int
    index: int
    overhead: int


def calendar(prefix, n):
    pos, neg = (raw(prefix, n, b) for b in (True, False))
    _, after, payload = target(n)
    index = len(pos)+after
    win = check(PROGRAM, 3, pos, neg, index)
    _, stride, _ = calibration(pos, neg, index)
    if stride & (stride-1):
        raise AssertionError("expected dyadic stride")
    read = win.period*launch(3*index, payload)
    if (read-win.start != win.period*launch(0, pos)
            or not win.start < read < 2*win.start
            or not read < date(read)+98 <= date(read, read//4)+98 < win.end):
        raise AssertionError("outside marked command")
    return Entry(win.start, read, date(read)+98, win.end, index, stride.bit_length())


def family(p, n):
    if p < 0:
        raise ValueError("negative prefix length")
    entries = [calendar("".join(bits), n) for bits in product("01", repeat=p)]
    if len({a.launch for a in entries}) != 1 << p:
        raise AssertionError("repeated launch")
    if len({(a.read, a.stop, a.index, a.overhead) for a in entries}) != 1:
        raise AssertionError("different calendars")
    return entries


def toy():
    """Exercise the bounded phase search on a small moving Rule 30 tap."""
    start = 1 << 1024
    k, gap, stride = 8, 96, 8
    tap = (evolve(start, 1 << k) ^ start).bit_length()-1
    if tap < 0 or gap*stride != 3 << k:
        raise AssertionError("toy calibration")
    x = start
    signal = []
    for _ in range(256+gap*2*stride):
        signal.append((x >> tap) & 1)
        x = evolve(x, 1)
    phases = Counter()
    for offset in range(256):
        s = signal[offset::gap]
        for i in range(stride+1):
            if s[i+stride] == s[i]:
                raise AssertionError("tap inversion")
        first = next(i for i in range(2*stride) if s[i] and not s[i+1])
        phases[first] += 1
    if max(phases.values()) < 256//(2*stride):
        raise AssertionError("pigeonhole bound")
    return phases


def fit(upper, t, r, target_row):
    """Finite westward inversion. The boundary moves one site per tick."""
    rows = [upper]
    for _ in range(t):
        rows.append(step(rows[-1]))
    value = target_row
    for j in reversed(range(t)):
        pos = r-(t-j-1)
        old = (rows[j] >> pos) << pos
        for k in range(pos, 0, -1):
            pair = (old >> k) & 3
            old |= (((value >> k) & 1) ^ bool(pair)) << (k-1)
        value = old
    return value


def intervention(t, upper):
    """Check the one-cell and compensated diagnostics on a small Shell."""
    if t < 1 or upper < 0:
        raise ValueError("positive read time and nonnegative upper required")
    due = date(t)
    stop = due+128
    origin = stop+64
    base = origin+41*(t+7)
    port = base+33
    ray = port-t
    field = sum(((COLUMNS[i % 533] >> 6) & 1) << (base-i) for i in range(base+1))
    wall = field | (PLATE << (base+1))
    initial = upper << ray
    if not evolve(initial, t) >> ray & 1:
        initial ^= 1 << ray
    positive = fit(initial, t, port-1, wall)
    negative = fit(initial ^ (1 << ray), t, port-1, wall)
    a, b = positive, negative
    saved = []
    for u in range(t+1):
        lo = ray+u-40*(t-u)-115
        diff = (a ^ b) >> u << u
        if diff.bit_length() != ray+u+1 or diff & ((1 << (lo+1))-1):
            raise AssertionError(("unbounded compensation", u))
        saved.append(diff.bit_count())
        single = a ^ (1 << (ray+u))
        if evolve(single, t-u) >> (ray+u) != evolve(b, t-u) >> (ray+u):
            raise AssertionError("incorrect tap projection")
        if u < t:
            a, b = step(a), step(b)
    if saved[-1] != 1 or a >> port & 1 != 1 or b >> port & 1:
        raise AssertionError("final single flip")
    if trace(positive, origin, 0, stop).two != due+98:
        raise AssertionError("missing active alarm")
    if any(x is not None for x in trace(negative, origin, 0, stop)):
        raise AssertionError("unexpected alarm")
    return saved


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix_length", type=int)
    parser.add_argument("n", type=int)
    opt = parser.parse_args()
    values = family(opt.prefix_length, opt.n)
    a = values[0]
    print(len(values), "distinct launches in command", a.index)
    print("read bits", a.read.bit_length(), "alarm bits", a.stop.bit_length(),
          "calibration overhead", a.overhead)
    print("toy phase counts", sorted(toy().items()))
    print("changed sites until the read", intervention(9, 0x1F82))
