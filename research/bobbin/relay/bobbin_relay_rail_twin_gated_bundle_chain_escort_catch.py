"""Co-located arrivals at a literal stop bit.

The control generators take only raw samples. The scheduler detects
co-location in the return phases, then reads that same physical cell.
The oracle in plan computes check windows independently of the two paths.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    Move, View, ZERO, beat, jump, periodic, plus, reach, slot, tap, wire,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def mark(g):
    return 45279*g+10389


def install(g, lines, i):
    row = periodic(g, lines, len(lines)*i)
    return Row(row.data, row.start+mark(g), row.left, row.right)


def adjust(g, p, sign):
    return plus(ZERO, View(p.time, p.rays+sign*mark(g)))


def clock(g, d):
    rate = 5*g-1
    step = beat(g, 2*d, rate*(2*d)+d)
    move = Move(adjust(g, step, -1))
    while (yield move):
        move = Move(step)
    back = beat(g, 1, rate-2)
    yield Move(adjust(g, back, 1), True)
    while True:
        yield Move(back, True)


def data(g, d):
    rate = 5*g-1
    step = beat(g, 1, rate+d)
    move = Move(adjust(g, step, -1))
    while (yield move):
        move = Move(step)
    last = ZERO
    for a in range(1, g):
        site = wire(g, a)
        move, last = Move(jump(last, site)), site
        if not (yield move):
            break
    else:
        raise ValueError("missing multiplier")
    for z in range(1, g+1):
        site = reach(g, z)
        move, last = Move(jump(last, site)), site
        if (yield move):
            break
    else:
        raise ValueError("missing adjustment")
    for w in range(1, g):
        site = slot(g, z, w)
        move, last = Move(jump(last, site)), site
        if not (yield move):
            break
    else:
        raise ValueError("missing payment")

    c = w+d-z
    if c <= 0 or c%2 or a%2:
        raise ValueError("expected positive even credit and even multiplier")
    span = 2*d-1+a//2
    back = beat(g, span, rate*span-a)
    prefix = jump(last, beat(g, c//2, (rate-2)*(c//2)))
    yield Move(plus(prefix, adjust(g, back, 1)), True)
    while True:
        yield Move(back, True)


def meet(g, d, origin, read):
    agents = data(g, d), clock(g, d)
    moves = [next(a) for a in agents]
    at = [plus(origin, m.stride) for m in moves]
    while at[0] != at[1] or not all(m.returning for m in moves):
        tick = min(p.time for p in at)
        cells = {}
        for j in range(2):
            if at[j].time != tick:
                continue
            bit = None
            if not moves[j].returning:
                point = tap(at[j])
                if point not in cells:
                    cells[point] = read(point)
                bit = cells[point]
            moves[j] = agents[j].send(bit)
            at[j] = plus(at[j], moves[j].stride)
    return at[0]


def trial(g, d, read, steps):
    """Stop at a raw high or after the test's transition budget is spent."""
    if not (0 < d <= g and g >= 2 and d%2 == 0 and steps >= 1):
        raise ValueError("invalid width, dimension or replay length")
    events = [(ZERO, read(tap(ZERO)))]
    for _ in range(steps):
        p, high = events[-1]
        if high:
            break
        p = meet(g, d, p, read)
        events.append((p, read(tap(p))))
    return events


def plan(g, lines, i, steps):
    d = len(lines)
    if not (0 < d <= g and g >= 2 and d%2 == 0 and i > 0 and i%2 == 0 and steps >= 1):
        raise ValueError("invalid initial register, width, dimension or replay length")
    events = [(ZERO, 0)]
    cells = {tap(ZERO): 0}

    def window(p, bit):
        if cells.setdefault(tap(p), int(bit)) != int(bit):
            raise ValueError("conflicting samples")

    for _ in range(steps):
        start, high = events[-1]
        if high:
            break

        def frame(r, residual, shifted):
            view = View(15*((8229*g-1)*r+d*residual),
                        181116*g*r-(mark(g) if shifted else 0))
            return plus(start, view)

        for k in range(1, i+1):
            low = frame(k, k, True)
            window(low, k != i)
            window(frame(2*d*k, k, True), k != i)
        q, digit = divmod(i, d)
        a, b = lines[digit]
        n = a*q+b
        z, w = a*digit+1, d*(b-1)+1
        if not (a%2 == 0 and d+2 <= a < g-1 and z <= g and 1 <= w < g and d*n > a*i):
            raise ValueError("branch outside the checked domain")
        if (lines[n%d] is None) != bool(n%2):
            raise ValueError("terminal tag mismatch")

        def stage(length, fuel, ticks, rays):
            return plus(low, View(14850*length+1140*fuel+ticks, 21796*length+1687*fuel+rays))

        for j in range(1, a+1):
            window(stage(g+1+j, g, 795+15*(j+2), 1134), j != a)
        for j in range(1, z+1):
            window(stage(2*g+j+1, 2*g, 293+15*(g+1), 409), j == z)
        for j in range(1, w+1):
            window(stage(5*g+j, 3*g, 795+15*(3*g-z+j+1), 1134), j != w)
        end = frame(2*d*i+d//2*n, i-n, False)
        window(end, n%2)
        events.append((end, n%2))
        i = n
    return dict(sorted(cells.items())), events


def replay(g, lines, i, steps, backend="auto"):
    cells, predicted = plan(g, lines, i, steps)
    name, samples = sample(install(g, lines, i), list(cells), backend)
    observed = {p: int(word) for p, word in zip(cells, samples)}
    if observed != cells:
        raise RuntimeError("raw pin or command mismatch")
    events = trial(g, len(lines), observed.pop, steps)
    if observed or events != predicted:
        raise RuntimeError("wrong meeting or skipped sample")
    return name, len(cells), [(tap(p), high) for p, high in events]


if __name__ == "__main__":
    print(replay(6, ((4, 1), None), 2, 2), flush=True)
