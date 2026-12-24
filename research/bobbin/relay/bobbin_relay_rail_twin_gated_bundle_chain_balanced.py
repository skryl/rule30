"""Balanced residue table under Rule 30 with no external index phase.

The observer tests a unary trigger, a bounded opcode and consecutive
cells after the guard collision. The event scheduler stores coordinates
for moving markers. The program and input are used only at installation
and for independent verification.
"""

from itertools import repeat
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, center, contact, plus, stride, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import block, data
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def program(g, lines):
    d = len(lines)
    if not 0 < d <= g:
        raise ValueError("expected 0 < dimension <= width")

    def direct(w):
        if not 0 <= w < g:
            raise ValueError("punch outside the first half-slot")
        return [0]*w + [g] + [0]*(2*g-w-1)

    def adjust(h):
        if not 1 <= h <= g:
            raise ValueError("load outside the first half-slot")
        return [h, g-h] + [0]*(2*g-2)

    words = []
    for r, line in enumerate(lines):
        a, b = (d, r) if line is None else line
        if min(a, b) < 0:
            raise ValueError("negative coefficient")
        w = a*r + 1
        words.extend(direct(0 if line is None else a+1))
        words.extend(adjust(w))
        words.extend(direct(0 if b == 0 else d*(b-1)+1))
        words.extend(adjust(g+1-w))
    return tuple(words)


def install(g, lines, i):
    west = []
    rear = 0
    for preset in program(g, lines):
        west.append(block(preset, rear > 0)[::-1])
        rear = rear-1 if rear else preset
    if rear:
        raise ValueError("uncleared final rear")
    return Row(data(i), 408, "".join(west))


def beat(g, frames, pulses):
    return stride(g, 4*frames, pulses)


class Hit(NamedTuple):
    opcode: int
    gate: View
    start: View
    strike: View
    sign: int
    release: View


def observe(g, d, read, origin=View(0, 0)):
    """Use pulse lows, a finite opcode and a sign."""
    if not 0 < d <= g:
        raise ValueError("expected 0 < dimension <= width")
    rate = 5*g-1
    at = origin
    while read(tap(at)):
        at = plus(at, beat(g, 1, rate+1))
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

    # Simulate the selected lane of a finite bank launched at origin.
    a = d if j == 1 else j-2
    offset = 3*g+1-d
    delay = View(15630, 22916)
    first = plus(plus(plus(origin, center(g)), stride(g, 2, offset)), delay)
    lead = beat(g, d+1, rate*(d+1)+1-a)
    after = plus(plus(at, stride(g, 2, offset-j)), delay)
    trail = beat(g, d, rate*d-a)
    start = contact(first, repeat(lead), after, repeat(trail))
    point = plus(start, View(15, 15))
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
    return Hit(j, gate, start, strike, sign, release)


def expected(g, lines, i, origin=View(0, 0)):
    """Derive the scan cone directly from front and rear at the payment."""
    d = len(lines)
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    opcode = 1 if lines[r] is None else a+2
    cells = {}
    for k in range(i+1):
        gate = plus(origin, beat(g, k, 5*g*k))
        cells[tap(gate)] = int(k < i)
    for j in range(opcode+1):
        cmd = plus(plus(gate, center(g)), View(15*j, 0))
        cells[tap(cmd)] = int(j < opcode)

    frames = (d+1)*i
    rear = 0 if b == 0 else d*(b-1)+1
    front = i+(5*g-1)*frames+g+(2*g-a*r-1)+rear+1
    credit = front+int(not rear)
    count = a*q+max(b, 1)
    slots = 4*frames+2
    stage = plus(plus(origin, stride(g, slots, 0)), center(g))
    point = plus(stage, View(15630+15*credit, 22916))
    start = View(point.time-15*d*count, point.rays)
    for k in range(count+1):
        first = plus(start, View(15*d*k+15, 15))
        strike = plus(first, View(1, 0))
        cells[tap(first)] = int(k != count or b > 0)
        cells[tap(strike)] = int(k == count)
    release = plus(strike, View(15*d if b else 0, 0))
    return cells, Hit(opcode, gate, start, strike, int(b > 0), release)


def replay(g, lines, i, *, backend="auto"):
    windows, target = expected(g, lines, i)
    engine, bits = sample(install(g, lines, i), list(windows), backend)
    raw = {p: int(b) for p, b in zip(windows, bits)}
    if raw != windows:
        raise ValueError("guard train disagrees with the expected code")
    events = observe(g, len(lines), raw.pop)
    if raw or events != target:
        raise ValueError("probe missed a cell or endpoint")
    return engine, events


if __name__ == "__main__":
    for options in [(3, ((0, b), None), 0) for b in (0, 1)] + [
        (3, ((0, 0), (1, 1)), 1), (3, ((1, 0), (1, 1)), 2),
    ]:
        print(options, replay(*options), flush=True)
