"""Independent data and clock probes with one co-located return.

The control generators exchange no information. Their only feedback
is a raw cell at the endpoint of a fixed hop. The replay scheduler
installs the generators at the same point, advances each separately,
and detects simultaneous return pulses at a single site.
"""

from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_junction import (
    View, beat, jump, periodic, plus, reach, slot, tap, wire,
)
from research.general.orbits.orbits import sample


class Move(NamedTuple):
    stride: View
    returning: bool = False


ZERO = View(0, 0)


def clock(g, d):
    """Two constant strides. Only the physical low switches mode."""
    e = 5*g-1
    step = Move(ZERO)
    while (yield step):
        step = Move(beat(g, 2*d, e*(2*d)+d))
    yield Move(ZERO, True)
    while True:
        yield Move(beat(g, 1, e-1), True)


def data(g, d):
    """Bounded serial reads, then a branch-dependent constant stride."""
    e = 5*g-1
    step = Move(ZERO)
    while (yield step):
        step = Move(beat(g, 1, e+d))

    last = wire(g, None)
    if not (yield Move(last)):
        return
    for a in range(1, g):
        site = wire(g, a)
        step, last = Move(jump(last, site)), site
        if not (yield step):
            break
    else:
        raise ValueError("missing multiplier")
    for z in range(1, g+1):
        site = reach(g, z)
        step, last = Move(jump(last, site)), site
        if (yield step):
            break
    else:
        raise ValueError("missing adjustment")
    for w in range(1, g):
        site = slot(g, z, w)
        step, last = Move(jump(last, site)), site
        if not (yield step):
            break
    else:
        raise ValueError("missing payment")

    c = w+d-z
    if c < 1:
        raise ValueError("nonpositive credit")
    yield Move(jump(last, beat(g, c, (e-1)*c)), True)
    span = 2*d-1+a
    while True:
        yield Move(beat(g, span, e*span-a), True)


def advance(g, d, origin, read):
    if not (0 < d <= g and g >= 2):
        raise ValueError("unsupported width or divisor")
    agents = data(g, d), clock(g, d)
    moves = [next(agent) for agent in agents]
    at = [plus(origin, move.stride) for move in moves]

    def deliver(j, bit):
        moves[j] = agents[j].send(bit)
        at[j] = plus(at[j], moves[j].stride)

    while True:
        tick = min(p.time for p in at)
        cells = {}
        stopped = False
        for j in (0, 1):
            if at[j].time == tick and not moves[j].returning:
                p = tap(at[j])
                if p not in cells:
                    cells[p] = read(p)
                try:
                    deliver(j, cells[p])
                except StopIteration:
                    stopped = True
        if stopped:
            return None
        if at[0] == at[1] and all(m.returning for m in moves):
            return at[0]
        for j in (0, 1):
            if at[j].time == tick and moves[j].returning:
                deliver(j, None)


def trial(g, d, read, steps):
    points = [ZERO]
    for _ in range(steps):
        p = advance(g, d, points[-1], read)
        points.append(p)
        if p is None:
            break
    return points


def plan(g, lines, initial, steps):
    """Independent stage offsets and successor positions."""
    d = len(lines)
    if not (0 < d <= g and g >= 2 and initial >= 0 and steps >= 1):
        raise ValueError("invalid input")
    cells = {}
    points = [ZERO]
    i = initial

    def frame(r, v):
        return plus(points[-1], View(30840*g*(4*r)+15*v, 45279*g*(4*r)))

    def window(p, bit):
        if cells.setdefault(tap(p), int(bit)) != int(bit):
            raise ValueError("incompatible raw samples")

    for _ in range(steps):
        for k in range(i+1):
            at = frame(k, (5*g-1+d)*k)
            window(at, k != i)
        q, digit = divmod(i, d)
        line = lines[digit]

        def stage(length, fuel, ticks, rays):
            return plus(at, View(14850*length+1140*fuel+ticks, 21796*length+1687*fuel+rays))

        test = stage(g+1, g, 825, 1135)
        window(test, line is not None)
        for k in range(i+1):
            off = 2*d*k
            p = frame(off, (5*g-1)*off+d*k)
            if line is None and p.time > test.time:
                break
            window(p, k != i)
        if line is None:
            points.append(None)
            break
        a, b = line
        n = a*q+b
        z = 1+a*digit
        w = d*(b-1)+1
        if not (d+2 <= a < g-1 and z <= g and 1 <= w < g and d*n > a*i):
            raise ValueError("branch outside tested domain")
        for j in range(1, a+1):
            window(stage(g+1+j, g, 795+15*(j+2), 1134), j != a)
        for j in range(1, z+1):
            window(stage(2*g+j+1, 2*g, 293+15*(g+1), 409), j == z)
        for j in range(1, w+1):
            window(stage(5*g+j, 3*g, 795+15*(3*g-z+j+1), 1134), j != w)

        distance = d*(2*i+n)
        points.append(frame(distance, (5*g-1)*distance+d*(i-n)))
        i = n
    return dict(sorted(cells.items())), points


def replay(g, lines, initial, steps, *, backend="auto"):
    cells, target = plan(g, lines, initial, steps)
    engine, bits = sample(periodic(g, lines, len(lines)*initial), list(cells), backend)
    raw = {p: int(v) for p, v in zip(cells, bits)}
    if raw != cells:
        raise ValueError("physical sample mismatch")
    actual = trial(g, len(lines), raw.pop, steps)
    if raw or actual != target:
        raise ValueError("missed a sample or endpoint")
    return engine, len(cells), max(t for t, _, _ in cells), actual


if __name__ == "__main__":
    for case in [(5, ((3, 1),), 1, 1), (6, ((4, 1), None), 0, 2)]:
        print(case, replay(*case), flush=True)
