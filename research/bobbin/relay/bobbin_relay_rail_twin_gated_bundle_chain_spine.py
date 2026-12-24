"""Rule 30 spine reader with one global line in spacetime.

The reader moves one probe through a sequence of single-cell taps.
Its return test compares the absolute probe position to the given
straight line. This is external geometry, not a Rule 30 cell.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_junction import (
    View, beat, jump, periodic, plus, reach, slot, tap, wire,
)
from research.general.orbits.orbits import sample


def beam(g, k):
    return beat(g, k, (5*g-2)*k)


def on_line(g, point):
    step = beam(g, 1)
    return point.time*step.rays == point.rays*step.time


def advance(g, d, origin, read, line=on_line):
    """Walk just the successful path. No source argument or table."""
    if not (0 < d <= g and g >= 2):
        raise ValueError("unsupported width or divisor")
    if not line(g, origin):
        raise ValueError("off-line origin")
    at = origin
    e = 5*g-1
    while read(tap(at)):
        at = plus(at, beat(g, 1, e+d))

    # Move through all three bounded fields in chronological order.
    last = wire(g, None)

    def go(relative):
        nonlocal last
        jump(last, relative)  # check the hop is causal
        last = relative
        return read(tap(plus(at, last)))

    if not go(last):
        return None
    a = next(j for j in range(1, g) if not go(wire(g, j)))
    z = next(j for j in range(1, g+1) if go(reach(g, j)))
    w = next(j for j in range(1, g) if not go(slot(g, z, j)))

    # The following constants depend only on the finite branch.
    c = w+d-z
    span = a-d-1
    if c < 1 or span < 1:
        raise ValueError("row outside the growing class")
    target = beam(g, c)
    point = plus(plus(at, last), jump(last, target))
    stride = beat(g, span, e*span-a)
    while not line(g, point):
        point = plus(point, stride)
    return point


def trial(g, d, read, steps, line=on_line):
    points = [View(0, 0)]
    for _ in range(steps):
        point = advance(g, d, points[-1], read, line)
        points.append(point)
        if point is None:
            break
    return points


def plan(g, lines, initial, steps):
    """Independent stage accounting and scaled argument displacement."""
    d = len(lines)
    if not (0 < d <= g and g >= 2 and initial >= 0 and steps >= 1):
        raise ValueError("invalid input")
    windows = {}
    points = [View(0, 0)]
    i = initial
    last = points[0]

    def record(p, value):
        nonlocal last
        jump(last, p)
        last = p
        windows[tap(p)] = int(value)

    for _ in range(steps):
        for k in range(i+1):
            at = plus(points[-1], beat(g, k, (5*g-1+d)*k))
            record(at, k < i)
        q, r = divmod(i, d)
        line = lines[r]

        def stage(length, fuel, ticks, rays):
            return plus(at, View(14850*length+1140*fuel+ticks, 21796*length+1687*fuel+rays))

        record(stage(g+1, g, 825, 1135), line is not None)
        if line is None:
            points.append(None)
            break
        a, b = line
        z = 1+a*r
        w = d*(b-1)+1
        if not (d+2 <= a < g-1 and z <= g and 1 <= w < g and d*b > a*r):
            raise ValueError("branch outside tested domain")
        for j in range(1, a+1):
            record(stage(g+1+j, g, 795+15*(j+2), 1134), j != a)
        for j in range(1, z+1):
            record(stage(2*g+j+1, 2*g, 293+15*(g+1), 409), j == z)
        for j in range(1, w+1):
            record(stage(5*g+j, 3*g, 795+15*(3*g-z+j+1), 1134), j != w)

        i = a*q+b
        point = beam(g, d*(i-initial))
        jump(last, point)
        points.append(point)
    return windows, points


def replay(g, lines, initial, steps, *, backend="auto"):
    cells, target = plan(g, lines, initial, steps)
    row = periodic(g, lines, len(lines)*initial)
    engine, bits = sample(row, list(cells), backend)
    raw = {p: int(v) for p, v in zip(cells, bits)}
    if raw != cells:
        raise ValueError("physical sample mismatch")
    actual = trial(g, len(lines), raw.pop, steps)
    if raw or actual != target:
        raise ValueError("missed a field or line contact")
    return engine, actual


if __name__ == "__main__":
    for case in [(5, ((3, 1),), 1, 1), (6, ((4, 1), None), 0, 2)]:
        print(case, replay(*case), flush=True)
