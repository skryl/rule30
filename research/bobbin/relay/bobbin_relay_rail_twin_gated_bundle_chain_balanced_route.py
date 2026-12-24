"""Return contacts for balanced Rule 30 rows, without a phase counter."""

from itertools import repeat

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced import (
    View, beat, center, contact, expected, install, observe, plus, tap,
)
from research.general.orbits.orbits import sample


def restart(g, d, hit, origin=View(0, 0)):
    """External marker motion using the observed opcode and release."""
    j, gate, start, _, _, release = hit
    if not 0 < d <= g or not 1 <= j <= g:
        raise ValueError("bad dimensions or opcode")
    a = d if j == 1 else j-2
    rate = 5*g-1
    dock = beat(g, d, rate*d)
    sweep = 3*d
    beacon = repeat(beat(g, sweep, rate*sweep+1))
    guide = repeat(beat(g, sweep-1, rate*(sweep-1)))
    aligned = contact(plus(origin, dock), beacon, plus(gate, dock), guide)

    # Start the reference at a fixed displacement from the payment
    # contact. The other marker waits for the two-bit release.
    fare = rate*d-1
    rack = plus(start, View(16+15*d, 15))
    run = beat(g, d, fare)
    signal = beat(g, d, fare-d)
    linked = contact(rack, repeat(run), release, repeat(signal))
    trim = plus(View(45720*g-15676, 67075*g-22931), beat(g, d-1, rate*(d-1)))
    reach = 2*d-1
    follower = beat(g, reach, rate*reach+a)
    return contact(plus(linked, trim), repeat(follower), aligned, repeat(run))


def alarm(g, read, origin):
    point = origin
    while read(tap(point)):
        point = plus(point, beat(g, 1, 5*g))
    return not read(tap(plus(plus(point, center(g)), View(15, 0))))


def endpoint(g, d, i, n):
    """Independent whole-row arithmetic. Not used by restart."""
    frames = d*(3*i+1+n)
    return beat(g, frames, i+(5*g-1)*frames-n)


def plan(g, lines, i):
    cells, _ = expected(g, lines, i)
    d = len(lines)
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    n = a*q+b
    point = endpoint(g, d, i, n)
    for k in range(n+1):
        gate = plus(point, beat(g, k, 5*g*k))
        cells[tap(gate)] = int(k < n)
    stop = lines[n % d] is None
    cells[tap(plus(plus(gate, center(g)), View(15, 0)))] = int(not stop)
    return cells, point, stop


def trial(g, d, read):
    events = observe(g, d, read)
    point = restart(g, d, events)
    return point, alarm(g, read, point)


def replay(g, lines, i, *, backend="auto"):
    windows, point, stop = plan(g, lines, i)
    engine, bits = sample(install(g, lines, i), list(windows), backend)
    cells = {p: int(b) for p, b in zip(windows, bits)}
    if cells != windows:
        raise ValueError("unexpected physical trajectory")
    actual = trial(g, len(lines), cells.pop)
    if cells or actual != (point, stop):
        raise ValueError("probe selected the wrong arrival")
    return engine, actual


if __name__ == "__main__":
    for options in [(3, ((0, b), None), 0) for b in (0, 1)]:
        print(options, replay(*options), flush=True)
