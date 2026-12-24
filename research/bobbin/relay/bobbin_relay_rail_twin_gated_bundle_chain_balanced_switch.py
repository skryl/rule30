"""Six physical command outputs. Each is a separate single-cell test."""

from itertools import repeat

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced import (
    Hit, View, beat, contact, expected as old_expected, install, plus, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_route import (
    endpoint, restart,
)
from research.general.orbits.orbits import sample


def panel(labels):
    if labels < 1:
        raise ValueError("at least one label required")
    return (None,) + tuple(labels*c for c in (2, 3, 6, 12, 18))


def wire(g, a):
    """None is stop. The other wires select the indicated multiplier."""
    if a is None:
        return View(15990*g+15675, 23483*g+22931)
    if not 0 <= a < g:
        raise ValueError("wire outside slot")
    return View(15990*g+14865*a+15675, 23483*g+21796*a+22930)


def find_gate(g, read, origin):
    point = origin
    while read(tap(point)):
        point = plus(point, beat(g, 1, 5*g))
    return point


def switches(g, lanes, read, origin=View(0, 0)):
    gate = find_gate(g, read, origin)
    active = [a for a in lanes if not read(tap(plus(gate, wire(g, a))))]
    if len(active) != 1:
        raise ValueError("missing response or multiple active wires")
    return gate, active[0]


def observe(g, d, lanes, read, origin=View(0, 0)):
    """Simulate the active lane of the prelaunched reference bank."""
    gate, choice = switches(g, lanes, read, origin)
    a = d if choice is None else choice
    delay = View(77715*g+15645-15*d, 114041*g+22916)
    arm = wire(g, choice)
    hop = View(delay.time-arm.time, delay.rays-arm.rays)
    rate = 5*g-1
    lead = beat(g, d+1, rate*(d+1)+1-a)
    trail = beat(g, d, rate*d-a)
    start = contact(plus(origin, delay), repeat(lead),
                    plus(plus(gate, arm), hop), repeat(trail))
    point = plus(start, View(15, 15))
    while True:
        sign = read(tap(point))
        strike = plus(point, View(1, 0))
        strobe = read(tap(strike))
        if strobe:
            release = plus(strike, View(15*d if sign else 0, 0))
            break
        if not sign:
            raise ValueError("unexpected guard output 00")
        point = plus(strike, View(15*d-1, 0))
    # Hit stores a lane name in the older scheduler's notation.
    return Hit(1 if choice is None else choice+2, gate, start, strike, sign, release)


def expected(g, lines, i, lanes, origin=View(0, 0), *, scan_only=False):
    old, shot = old_expected(g, lines, i, origin)
    cells = {p: b for p, b in old.items() if p[0] <= shot.gate.time}
    row = lines[i % len(lines)]
    active = None if row is None else row[0]
    for choice in lanes:
        cells[tap(plus(shot.gate, wire(g, choice)))] = int(choice != active)
    if scan_only:
        return cells, (shot.gate, active)
    cells.update((p, b) for p, b in old.items() if p[0] >= shot.start.time)
    return cells, shot


def plan(g, lines, i, lanes):
    cells, _ = expected(g, lines, i, lanes)
    d = len(lines)
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    n = a*q+b
    point = endpoint(g, d, i, n)
    for k in range(n+1):
        gate = plus(point, beat(g, k, 5*g*k))
        cells[tap(gate)] = int(k != n)
    stop = lines[n % d] is None
    cells[tap(plus(gate, wire(g, None)))] = int(not stop)
    return cells, (point, stop)


def trial(g, d, lanes, read):
    hit = observe(g, d, lanes, read)
    point = restart(g, d, hit)
    gate = find_gate(g, read, point)
    return point, not read(tap(plus(gate, wire(g, None))))


def replay(g, lines, i, lanes, *, backend="auto", scan_only=False):
    if scan_only:
        windows, target = expected(g, lines, i, lanes, scan_only=True)
    else:
        windows, target = plan(g, lines, i, lanes)
    engine, bits = sample(install(g, lines, i), list(windows), backend)
    raw = {p: int(b) for p, b in zip(windows, bits)}
    if raw != windows:
        raise ValueError("unexpected physical trajectory")
    if scan_only:
        actual = switches(g, lanes, raw.pop)
    else:
        actual = trial(g, len(lines), lanes, raw.pop)
    if raw or actual != target:
        raise ValueError("missed a physical command or return")
    return engine, actual


if __name__ == "__main__":
    # The one-label program decrements Y, returning to label zero either way.
    table = tuple((6, r) if r % 3 else (2, r//3) for r in range(6))
    print("six wires", replay(31, table, 0, panel(1), scan_only=True), flush=True)
    for payment in (0, 1):
        print("payment", payment, replay(3, ((0, payment), None), 0, (None, 0, 1, 2)),
              flush=True)
