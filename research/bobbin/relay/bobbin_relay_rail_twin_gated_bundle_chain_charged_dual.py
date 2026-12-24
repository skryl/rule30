"""Watch a charged row's signed payment. The table is unavailable to the observer.

Two sample tracks run in parallel. A scheduler indexes events in spacetime.
A terminal low and the sign are both needed to release the next signal.
"""

from itertools import repeat
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, center, contact, install, plus, stride, tap,
)
from research.general.orbits.orbits import sample


class Events(NamedTuple):
    phase: int
    opcode: int
    gate: View
    start: View
    low: View
    sign: int
    release: View


def post(d, r):
    lag = 2*d-r-1
    return View(786+14850*lag+15*d, 1120+21796*lag)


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
    pulse = plus(start, View(780+14850*lag, 1120+21796*lag))
    companion = plus(start, View(785+14850*lag, 1119+21796*lag))
    advance = View(15*d, 0)
    while read(tap(pulse)):
        pulse = plus(pulse, advance)
        companion = plus(companion, advance)

    # Only a terminal pair is consumed. The companion carries its bit
    # to the same rendezvous, one tick after observing the sign.
    sign = read(tap(companion))
    meet = plus(pulse, View(6, 0))
    if plus(companion, View(1, 1)) != meet:
        raise ValueError("noncoincident signed samples")
    release = plus(meet, advance) if sign else meet
    return Events(phase, j, gate, start, pulse, sign, release)


def expected(g, lines, i, origin=View(0, 0)):
    """Plan the windows independently from the charged credit identity."""
    d = len(lines)
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    j = 1 if lines[r] is None else a+2
    value = a*q+b
    raw = {}
    for k in range(i+1):
        gate = plus(origin, stride(g, 2*k, (4*g+1)*k))
        raw[tap(gate)] = int(k < i)
    for u in range(j+1):
        p = plus(plus(gate, center(g)), View(15*u, 0))
        raw[tap(p)] = int(u < j)
    slot = (2*d+2)*i+1
    due = (2*g+1)*i+g*slot+d*(b+1)-r
    raw_time = plus(plus(origin, stride(g, slot, due)), center(g))
    start = View(raw_time.time-15*d*value, raw_time.rays)
    lag = 2*d-r-1
    bias = plus(start, View(780+14850*lag, 1120+21796*lag))
    count = a*q+max(b, 1)
    for u in range(count+1):
        p = plus(bias, View(15*d*u, 0))
        raw[tap(p)] = int(u != count)
    raw[tap(View(p.time+5, p.rays-1))] = int(b > 0)
    return raw, Events(r, j, gate, start, p, int(b > 0), plus(raw_time, post(d, r)))


def replay(g, lines, i, *, backend="auto"):
    windows, target = expected(g, lines, i)
    engine, bits = sample(install(g, lines, i), list(windows), backend)
    cells = {p: int(b) for p, b in zip(windows, bits)}
    if cells != windows:
        raise ValueError("unexpected physical pulse or sign")
    result = observe(g, len(lines), cells.pop)
    if cells or result != target:
        raise ValueError("unexpected release")
    return engine, result


if __name__ == "__main__":
    for parameters in [(4, ((0, b), None), 0) for b in (0, 1)]:
        print(parameters, replay(*parameters), flush=True)
