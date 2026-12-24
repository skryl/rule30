"""A real stop command away from the prescribed run of a growing table.

All predicted sample positions are fixed before the native replay. Neither
the candidate nor the selected execution makes any edits to the orbit.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine import (
    advance, beam, on_line, periodic, plan, plus,
)
from research.general.orbits.orbits import sample


def center(g, d, i, k):
    """Absolute date and site of candidate k, without a first-low scan."""
    if g < 2 or d < 1 or min(i, k) < 0:
        raise ValueError("invalid width, radix or argument")
    r = (d+1)*k+i
    t = 123360*g*r + 15*((5*g-1)*r+d*i)
    return t, t+408-181116*g*r, 1


def stop_lane(g, d, i, k):
    t, x, _ = center(g, d, i, k)
    dt, dr = 15990*g+15675, 23483*g+22931
    return t+dt, x+dt-dr, 1


def itinerary(g, lines, i, k):
    """Cells expected during one visit from the chosen candidate."""
    d = len(lines)
    origin = beam(g, d*k)
    cells, points = plan(g, lines, i+k, 1)
    shifted = {(t+origin.time, x+origin.time-origin.rays, w): bit
               for (t, x, w), bit in cells.items()}
    target = plus(origin, points[1]) if points[1] is not None else None
    if shifted[center(g, d, i, k)] != 0:
        raise ValueError("missing center")
    if shifted[stop_lane(g, d, i, k)] != int(target is not None):
        raise ValueError("incorrect stop bit")
    return shifted, target


def replay(g=6, lines=((4, 2), None), i=0, count=2, *, backend="auto"):
    if count < 1:
        raise ValueError("empty candidate list")
    d = len(lines)
    wanted = {}
    routes = []
    for k in range(count):
        cells, target = itinerary(g, lines, i, k)
        for p, bit in cells.items():
            if wanted.setdefault(p, bit) != bit:
                raise ValueError("inconsistent overlap")
        routes.append((cells, target))
    windows = sorted(wanted)
    row = periodic(g, lines, d*i)
    engine, bits = sample(row, windows, backend)
    observed = {p: int(b) for p, b in zip(windows, bits, strict=True)}
    if observed != wanted:
        raise ValueError("physical sample disagreement")
    results = []
    for k, (cells, target) in enumerate(routes):
        signals = {p: observed[p] for p in cells}
        origin = beam(g, d*k)
        if not on_line(g, origin):
            raise ValueError("off-line initial point")
        actual = advance(g, d, origin, signals.pop)
        if signals or actual != target:
            raise ValueError("reader mismatch")
        loc = stop_lane(g, d, i, k)
        results.append((loc[:2], observed[loc], actual))
    return engine, results


if __name__ == "__main__":
    print(replay())
