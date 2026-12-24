"""Charged residue rows. Replay direct successor events via a table-blind probe.

The event scheduler knows coordinates. Probe control uses only g, d, a
finite phase, an opcode in [1,g] and equality of simultaneous endpoints.
All queries are single raw Rule 30 cells. This file neither edits the row
during execution nor places the moving probes inside Rule 30.
"""

from itertools import repeat
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import data
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return import (
    Scheme, film,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_needle import (
    contact, plus, stride, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_port import View
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def bank(lines):
    """Pack one opcode and one payment slot per residue."""
    d = len(lines)
    if not d:
        raise ValueError("an empty residue table has no divisor")
    loads = []
    for r, line in enumerate(lines):
        a, b = (d, r) if line is None else line
        if min(a, b) < 0:
            raise ValueError("expected nonnegative coefficients")
        loads.extend((0 if line is None else a+1, d*(b+1)-r-1))
    return tuple(loads)


def install(g, lines, i):
    record = bank(lines)
    if g <= max(record) or i < 0:
        raise ValueError("insufficient width or negative input")
    return Row(data((2*g+1)*i), 408, film(Scheme(record, g, 0, 0, ())))


def center(g):
    return View(15990*g, 23483*g)


class Events(NamedTuple):
    phase: int
    opcode: int
    gate: View
    start: View
    low: View


def observe(g, d, read, origin=View(0, 0)):
    """Return events on a valid loaded row, including passive halt steps."""
    if not 0 < d <= g:
        raise ValueError("expected a positive dimension within the slot width")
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
    at = start
    while read(tap(at)):
        at = plus(at, View(15*d, 0))
    return Events(phase, j, gate, start, at)


def expected(g, lines, i, origin=View(0, 0)):
    """Independent window plan for a one-pass native replay only."""
    q, r = divmod(i, len(lines))
    d = len(lines)
    a, b = (d, r) if lines[r] is None else lines[r]
    opcode = 1 if lines[r] is None else a+2
    out = a*q+b
    samples = {}
    for k in range(i+1):
        gate = plus(origin, stride(g, 2*k, (4*g+1)*k))
        samples[tap(gate)] = int(k < i)
    for j in range(opcode+1):
        cmd = plus(plus(gate, center(g)), View(15*j, 0))
        samples[tap(cmd)] = int(j < opcode)
    # Derive the terminal pulse from the physical record at this slot.
    slot = (2*d+2)*i+1
    pulses = (2*g+1)*i+g*slot+d*(b+1)-r
    low = plus(plus(origin, stride(g, slot, pulses)), center(g))
    start = View(low.time-15*d*out, low.rays)
    for n in range(out+1):
        samples[tap(plus(start, View(15*d*n, 0)))] = int(n < out)
    return samples, Events(r, opcode, gate, start, low)


def replay(g, lines, i, *, backend="auto"):
    windows, target = expected(g, lines, i)
    engine, bits = sample(install(g, lines, i), list(windows), backend)
    raw = {p: int(b) for p, b in zip(windows, bits)}
    if raw != windows:
        raise ValueError("physical train disagrees with the expected code")
    events = observe(g, len(lines), raw.pop)
    if raw or events != target:
        raise ValueError("probe missed a cell or endpoint")
    return engine, events


if __name__ == "__main__":
    for options in [(4, ((0, b), None), 0) for b in (0, 1)] + [
        (4, ((0, 1), None), 1), (4, ((2, 1),), 1), (4, ((2, 1),), 2),
    ]:
        print(options, replay(*options), flush=True)
