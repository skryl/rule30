"""Continue from the signed cell release to the next visit and alarm."""

from itertools import repeat

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import (
    View, center, contact, expected, install, observe, plus, post, stride, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_route import (
    alarm, endpoint,
)
from research.general.orbits.orbits import sample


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
    rack = plus(start, post(d, r))
    relay = contact(rack, repeat(ahead), release, repeat(after))
    lag = 2*d-r-1
    extra = View(14850*(g-lag), 21796*(g-lag))
    bridge = View(30840*g-786-15*d, 45279*g-1120)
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
