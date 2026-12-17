"""One unit-speed marker and one direction bit between observations.

The outbound test can inspect the whole current crop. It reconstructs
the departure by left-permutive inversion. No prior crop or interval
is retained by the step function.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_stored.compass_growth_counter_stored import Deferred, Probe, State, encode, install, run, tick
from research.compass.tally.compass_tally import evolve


class Mark(NamedTuple):
    site: int
    outbound: bool


BOOT = Mark(0, True)
DUE = Mark(0, False)


def inverse(bits):
    """One triangular inverse, with the upper side blank."""
    a = b = 0
    result = []
    for value in reversed(bits):
        a, b = int(value) ^ (a | b), a
        result.append(str(a))
    return "".join(reversed(result))


def past(probe, j, *, marker=False):
    """Restore the addressable suffix at the departure j ticks earlier.

    Set marker only for ordinary marker observations. There the inverse
    can be accelerated by the proven suffix period.
    """
    if j < 0 or 2*j > probe.width:
        raise ValueError("bad displacement")

    def suffix(h):
        bits = probe.suffix(h)
        if marker:
            old = evolve(int(bits[::-1], 2), (-j) % h.radix)
            return format(old, f"0{len(bits)}b")[::-1]
        for _ in range(j):
            bits = inverse(bits)
        return bits
    return Probe(probe.width-2*j, suffix)


def turn(j, interval):
    if 2*j+2 <= interval:
        return Mark(j+1, True)
    return Mark(j if 2*j+1 == interval else max(0, j-1), False)


def advance(mark, probe, *, marker=False):
    """Read the current crop when outbound or due. Return next mark and report."""
    j, outbound = mark
    if j < 0:
        raise ValueError("negative site")
    if mark == BOOT:
        return DUE, None
    if j and not outbound:
        return Mark(j-1, False), None
    delay, result = tick(0, past(probe, j, marker=marker))
    if isinstance(delay, Deferred):
        # The first fresh calibration pulse alone takes 2**power ticks.
        if (2*j+2).bit_length() > delay.power:
            raise OverflowError("fresh calibration required")
        nxt = Mark(j+1, True)
    else:
        nxt = turn(j, delay+1)
    return nxt, None if outbound else result


def position(interval, elapsed):
    """Reference formula, independent of the online step."""
    if not 0 <= elapsed <= interval:
        raise ValueError("outside excursion")
    if elapsed == 0:
        return DUE
    if 2*elapsed <= interval:
        return Mark(elapsed, True)
    return Mark(interval-elapsed, False)


def check(word, count):
    """Replay all transition boundaries, including turns at very large times."""
    seed = install(word).date
    for v in run(word, count):
        length = v.remaining+1
        if not 1 < length <= 256*v.probe.width:
            raise AssertionError("countdown bound")
        half = length//2
        for j in sorted({0, 1, half-1, half, half+1, length-1}):
            if not 0 <= j < length:
                continue
            a = position(length, j)
            current = Probe.marker(seed+v.tick+j)
            b, event = advance(a, current, marker=True)
            if b != position(length, j+1) or abs(a.site-b.site) > 1:
                raise AssertionError(("bad motion", length, j, a, b))
            if event != (v.read if j == 0 else None):
                raise AssertionError("wrong event")
        yield v.tick, v.read, half, length % 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--count", type=int, default=3)
    args = parser.parse_args()
    word = encode((("decX", 0, 1), ("halt",)), State(0, args.x, args.y))
    for t, result, turn_at, pause in check(word, args.count):
        print(t, result, "turn at", turn_at, "pause", pause)
