"""Three fields and one meeting per Rule 30 residue transition.

The external reader knows g, d, the finite lane list, and whether the
first address uses a rear. It does not receive the source argument,
the instruction, or the quotient. The independent verification plan
does know the source and computes the expected cells and endpoint.
"""

from itertools import repeat
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced import (
    View, beat, contact, install as periodic, plus, stride, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_switch import wire
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_dispatch import install as dispatch
from research.general.orbits.orbits import sample


class Hit(NamedTuple):
    lane: int | None
    z: int
    w: int
    endpoint: View


def jump(x, y):
    delta = View(y.time-x.time, y.rays-x.rays)
    if plus(x, delta) != y:
        raise ValueError("inconsistent hop")
    return delta


def reach(g, z):
    return View(31995*g+14850*z+15158, 46966*g+21796*z+22205)


def slot(g, z, w):
    return plus(stride(g, 2, 3*g-z), wire(g, None if not w else w-1))


def constants(g, d, first, lane, z, w):
    """Finite branch data, precomputable before any input arrives."""
    if not (2 <= g and 0 < d <= g and 1 <= z <= g and 0 <= w < g):
        raise ValueError("unsupported dimensions or branch")
    e = 5*g-1
    a = d if lane is None else lane
    rate = g+2 if first else e+d
    span = 2*d-1
    trail = e*span-a
    offset = e*d+z-1-(w+d-1 if w else 0)
    start = beat(g, d, offset)
    charge = reach(g, z)
    fee = slot(g, z, w)
    path = wire(g, lane), jump(wire(g, lane), charge), jump(charge, fee), jump(fee, start)
    return path, start, beat(g, span+1, rate+trail), beat(g, span, trail)


def commands(g, d, first, lanes, read, origin):
    clock = beat(g, 1, g+2 if first else 5*g-1+d)
    at = origin
    while True:
        if first or not read(tap(at)):
            active = [a for a in lanes if not read(tap(plus(at, wire(g, a))))]
            if active:
                if len(active) != 1:
                    raise ValueError("ambiguous command")
                return at, active[0]
            if not first:
                raise ValueError("no command at the trigger")
        at = plus(at, clock)


def observe(g, d, first, lanes, read, origin=View(0, 0)):
    at, lane = commands(g, d, first, lanes, read, origin)
    z, = [h for h in range(1, g+1) if read(tap(plus(at, reach(g, h))))]
    w, = [v for v in range(g) if not read(tap(plus(at, slot(g, z, v))))]
    path, start, lead, chase = constants(g, d, first, lane, z, w)
    trailer = at
    for step in path:
        trailer = plus(trailer, step)
    # Only the selected pair of the prelaunched bank matters.
    end = contact(plus(origin, start), repeat(lead), trailer, repeat(chase))
    return Hit(lane, z, w, end)


def expected(g, lines, i, first, lanes, origin=View(0, 0)):
    """Use the logical machine and independent slot positions."""
    d = len(lines)
    q, r = divmod(i, d)
    a, b = (d, r) if lines[r] is None else lines[r]
    lane = None if lines[r] is None else a
    z = a*r+1
    w = 0 if b == 0 else d*(b-1)+1
    if lane not in lanes or not (z <= g and w < g):
        raise ValueError("uncovered row")
    e = 5*g-1
    count = (g+2)*i if first else d*i
    cells = {}
    for k in range(i+1):
        origin_date = (g+2)*k if first else (e+d)*k
        at = plus(origin, beat(g, k, origin_date))
        if not first:
            cells[tap(at)] = int(k != i)
        if first or k == i:
            for candidate in lanes:
                cells[tap(plus(at, wire(g, candidate)))] = int(k != i or candidate != lane)

    def point(stage, fuel, ticks, rays):
        return tap(plus(at, View(14850*stage+1140*fuel+ticks, 21796*stage+1687*fuel+rays)))

    for h in range(1, g+1):
        cells[point(2*g+h+1, 2*g, 293+15*(g+1), 409)] = int(h == z)
    for v in range(g):
        j = max(v-1, 0)
        pulse = g+2*g-z+j+2
        cells[point(5*g+1+j, 3*g, 795+15*pulse, 1134+int(v == 0))] = int(v != w)
    n = a*q+b
    frames = d*(1+2*i)
    earned = e*(frames-i if first else frames)
    endpoint = plus(origin, beat(g, frames, count+earned-d*n))
    return cells, Hit(lane, z, w, endpoint), n


def plan(g, lines, i, first, lanes, steps):
    if steps < 1:
        raise ValueError("expected at least one step")
    origin = View(0, 0)
    hits = []
    cells = {}
    for _ in range(steps):
        raw, target, i = expected(g, lines, i, first, lanes, origin)
        if not raw.keys().isdisjoint(cells):
            raise ValueError("overlapping verification windows")
        cells.update(raw)
        hits.append(target)
        origin, first = target.endpoint, False
    return cells, hits


def trial(g, d, first, lanes, read, steps):
    hits = []
    origin = View(0, 0)
    for _ in range(steps):
        hit = observe(g, d, first, lanes, read, origin)
        hits.append(hit)
        origin, first = hit.endpoint, False
    return hits


def replay(g, lines, i, first, steps, *, backend="auto"):
    lanes = (None, *range(g))
    cells, target = plan(g, lines, i, first, lanes, steps)
    row = dispatch(g, lines, i) if first else periodic(g, lines, len(lines)*i)
    engine, bits = sample(row, list(cells), backend)
    raw = {p: int(v) for p, v in zip(cells, bits)}
    if cells != raw:
        raise ValueError("unexpected field or command sample")
    actual = trial(g, len(lines), first, lanes, raw.pop, steps)
    if raw or actual != target:
        raise ValueError("missed a command or meeting")
    return engine, actual


if __name__ == "__main__":
    for args in [
        (2, ((0, 0),), 0, False, 4),
        (2, (None, (0, 0)), 1, True, 2),
        (2, (None, (0, 1)), 1, True, 2),
        (3, ((1, 0), (1, 1)), 1, False, 2),
    ]:
        print(args, replay(*args), flush=True)
