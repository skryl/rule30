"""Single-ray observations after a Rule 30 guard collides with a signed pulse.

The near and far collision results physically feed the next Rule 30 step.
Only the far rail and its immediate successor are queried. In chronological
order the pair 10 means wait, 01 zero payment and 11 positive payment.
"""

from itertools import repeat
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, center, contact, install, plus, stride, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import (
    expected as credit_schedule,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import post
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_route import (
    alarm, endpoint,
)
from research.general.orbits.orbits import sample


class Hit(NamedTuple):
    phase: int
    opcode: int
    gate: View
    start: View
    strike: View
    sign: int
    release: View


def observe(g, d, read, origin=View(0, 0)):
    """Use pulse lows, a finite label phase, a finite opcode and a sign."""
    if not 0 < 2*d <= g:
        raise ValueError("insufficient width for both samples")
    at = origin
    phase = 0
    while read(tap(at)):
        at = plus(at, stride(g, 2, 4*g+1))
        phase = (phase+1) % d
    gate = at
    at = plus(at, center(g))
    j = 0
    while read(tap(at)):
        j += 1
        if j > g:
            raise ValueError("no bounded opcode")
        at = plus(at, View(15, 0))
    if not j:
        raise ValueError("missing opcode lead pulse")

    # Select from the bank launched at origin. A marker for each bounded
    # phase and opcode can run independently, ignoring unmatched signals.
    a = d if j == 1 else j-2
    delta = g+d-phase+a*phase
    pitch = 2*d+2
    first = plus(plus(origin, center(g)), stride(g, 1, delta))
    lead = stride(g, pitch, g*pitch+2*g+1-a)
    after = plus(at, stride(g, 1, delta-j))
    trail = stride(g, 2*d, 2*d*g-a)
    start = contact(first, repeat(lead), after, repeat(trail))
    lag = 2*d-phase-1
    point = plus(start, View(795+14850*lag, 1135+21796*lag))
    while True:
        sign = read(tap(point))
        strike = plus(point, View(1, 0))
        strobe = read(tap(strike))
        if not sign:
            if not strobe:
                raise ValueError("no active output")
            release = strike
            break
        if strobe:
            release = plus(strike, View(15*d, 0))
            break
        point = plus(strike, View(15*d-1, 0))
    return Hit(phase, j, gate, start, strike, sign, release)


def expected(g, lines, i, origin=View(0, 0)):
    """A forward cone plan. Drop all earlier payment and sign samples."""
    d = len(lines)
    old, target = credit_schedule(g, lines, i, origin)
    cells = {p: b for p, b in old.items() if p[0] < target.start.time}
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    count = a*q+max(b, 1)
    for k in range(count+1):
        first = View(target.low.time+15-15*d*(count-k), target.low.rays+15)
        strike = plus(first, View(1, 0))
        cells[tap(first)] = int(k != count or b > 0)
        cells[tap(strike)] = int(k == count)
    return cells, Hit(r, target.opcode, target.gate, target.start, strike,
                      int(b > 0), plus(target.release, View(10, 15)))


def restart(g, d, events, origin=View(0, 0)):
    r, j, gate, start, _, _, release = events
    if not (0 <= r < d and 2*d <= g and 1 <= j <= g):
        raise ValueError("invalid dimensions or observed control")
    keep = 4*d-2*r

    # Start a second finite bank at the origin and guide it from the
    # index trigger. The event scheduler can evaluate the tracks lazily.
    dock = stride(g, keep, g*keep)
    pitch = 2*d+2
    beacon = repeat(stride(g, pitch, g*pitch+2*g+1))
    guide = repeat(stride(g, 2*d, 2*d*g))
    aligned = contact(plus(origin, dock), beacon, plus(gate, dock), guide)

    pulse = 4*d*g-(2*g+1)
    ahead = stride(g, 4*d, pulse)
    after = stride(g, 4*d, pulse-d)
    rack = plus(plus(start, post(d, r)), View(10, 15))
    relay = contact(rack, repeat(ahead), release, repeat(after))
    lag = 2*d-r-1
    extra = View(14850*(g-lag), 21796*(g-lag))
    bridge = View(30840*g-796-15*d, 45279*g-1135)
    arm = plus(plus(plus(relay, bridge), extra), stride(g, keep-3, 0))
    return contact(aligned, repeat(ahead), arm, repeat(View(15, 0)))


def plan(g, lines, i):
    """Independent sample windows for a first return and a second alarm."""
    cells, _ = expected(g, lines, i)
    d = len(lines)
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    value = a*q+b
    point = endpoint(g, d, i, value)
    for k in range(value+1):
        gate = plus(point, stride(g, 2*k, (4*g+1)*k))
        cells[tap(gate)] = int(k != value)
    stop = lines[value % d] is None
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
    for options in [(4, ((0, b), None), 0) for b in (0, 1)]:
        print(options, replay(*options), flush=True)
