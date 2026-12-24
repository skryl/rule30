"""Finite checks for the fixed-line obstruction.

Use three absolute points of one uninterrupted orbit. Compare the
known common west at early starts and record the first eastern
difference. The enormous uniform cutoff is a theorem, not a replay.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine import (
    beam, periodic,
)
from research.general.orbits.orbits import sample


def limits(g, d, radius, states=1):
    """Stride duration, ray width, common-block threshold, exclusive horizon."""
    if not 0 < d <= g or g < 2 or radius < 0 or states <= 0:
        raise ValueError("invalid parameters")
    cost = 8229*g-2
    duration = 15*cost*d
    width = 181116*g*d
    settle = (cost+1)*(radius//width+2)
    return duration, width, settle, duration*(settle+states)


def first_difference(a, b):
    """Offset east from the first character, or None on exact agreement."""
    if len(a) != len(b):
        raise ValueError("different window lengths")
    return next((j for j, (u, v) in enumerate(zip(a, b)) if u != v), None)


def scan(g, d, k, phase, west, east):
    """Sample west cells up to relative site 407, then east from 408."""
    dt, dw, _, _ = limits(g, d, east)
    if k < 0 or not 0 <= phase < dt or min(west, east) <= 0:
        raise ValueError("invalid sample")
    return dt*k+phase, 408+(dt-dw)*k-west, west+east


def replay(*, west=1024, east=32768, backend="auto"):
    """Table sending 2q to 4q+2 and stopping on odd arguments."""
    g, d = 6, 2
    phases = (0, 1, 15, 67)
    asks = [scan(g, d, k, phase, west, east) for k in range(3) for phase in phases]
    row = periodic(g, ((4, 2), None), 0)
    engine, rows = sample(row, asks, backend)
    results = []
    for j, phase in enumerate(phases):
        records = rows[j::len(phases)]
        if west <= phase or len(set(s[:west-phase] for s in records)) != 1:
            raise ValueError("common west mismatch")
        # The skipped candidate is 1 and the next genuine start is 2.
        match = first_difference(*records[1:])
        offset = None if match is None else match-west
        results.append((phase, west-phase, offset))
    return engine, [beam(g, d*k) for k in range(3)], results


if __name__ == "__main__":
    print(replay())
