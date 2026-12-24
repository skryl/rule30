"""Two synchronized probes on one orbit. Only raw cells steer them.

advance has no source table or unbounded coordinate comparison.
The scheduler maintains positions for sample lookup. Both probes use
shared finite control even at unbounded separation. That control has
not been implemented within Rule 30.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_junction import (
    View, jump, periodic, plus, reach, slot, tap, wire,
)
from research.general.orbits.orbits import sample


def cycle(g):
    return 8229*g-1


def step(g, distance, pulses):
    return View(15*pulses, 181116*g*distance)


def settle(g, d, phase):
    frames = d*(phase//(5*g-1)+1)
    return step(g, frames, cycle(g)*frames-d*phase)


def advance(g, d, pair, first, read):
    """Follow two periodic stride schedules until their respective lows."""
    if not (0 < d <= g and g >= 2):
        raise ValueError("unsupported width or divisor")
    x, y = pair
    period = cycle(g)
    phase = 0
    while read(tap(x)):
        carry, phase = divmod(phase+1, period)
        length = 1+8*d*carry
        pulses = period*length+d
        x = plus(x, step(g, length, pulses))
        y = plus(y, step(g, length+(1 if first else 2)*d*carry, pulses))

    # Three bounded serial reads by the data probe.
    last = wire(g, None)

    def go(relative):
        nonlocal last
        jump(last, relative)
        last = relative
        return read(tap(plus(x, last)))

    if not go(last):
        return None
    a = next(j for j in range(1, g) if not go(wire(g, j)))
    z = next(j for j in range(1, g+1) if go(reach(g, j)))
    w = next(j for j in range(1, g) if not go(slot(g, z, j)))
    credit = w+d-z
    if not (0 < credit < period):
        raise ValueError("unsupported credit")

    start = settle(g, d, phase)
    x = plus(plus(x, last), jump(last, start))
    y = plus(y, start)
    phase = 0
    while read(tap(y)):
        carry, phase = divmod(phase+1, period)
        extra, credit = divmod(credit+a, d*period)
        offset = d*(carry+extra)
        length = 2*d-1+4*offset
        pulses = period*length+d
        x = plus(x, step(g, length+offset, pulses))
        y = plus(y, step(g, length, pulses))

    final = settle(g, d, credit//d)
    return plus(x, final), plus(y, final)


def trial(g, d, read, steps):
    pairs = [(View(0, 0), View(0, 0))]
    for j in range(steps):
        pair = advance(g, d, pairs[-1], j == 0, read)
        pairs.append(pair)
        if pair is None:
            break
    return pairs


def plan(g, lines, initial, steps):
    """Independent closed forms from the table and replay of the source."""
    d = len(lines)
    if not (0 < d <= g and g >= 2 and initial >= 0 and steps >= 1):
        raise ValueError("invalid input")
    windows = {}
    pairs = [(View(0, 0), View(0, 0))]
    i = initial
    period = 8224*g+(5*g-1)
    previous = -1

    def window(p, bit):
        nonlocal previous
        if p.time <= previous:
            raise ValueError("sample times out of order")
        previous = p.time
        windows[tap(p)] = int(bit)

    def frame(r, p):
        return View(15*p, 45279*g*(4*r))

    for visit in range(steps):
        x, y = pairs[-1]
        for k in range(i+1):
            r = k+d*(8*(k//period))
            at = plus(x, frame(r, period*r+d*k))
            window(at, k != i)
        q, digit = divmod(i, d)
        line = lines[digit]

        def stage(length, fuel, ticks, rays):
            return plus(at, View(14850*length+1140*fuel+ticks, 21796*length+1687*fuel+rays))

        window(stage(g+1, g, 825, 1135), line is not None)
        if line is None:
            pairs.append(None)
            break
        a, b = line
        n = a*q+b
        z = 1+a*digit
        w = d*(b-1)+1
        c = d*n-a*i
        if not (d+2 <= a < g-1 and z <= g and 1 <= w < g and c > 0):
            raise ValueError("branch outside tested domain")
        for j in range(1, a+1):
            window(stage(g+1+j, g, 795+15*(j+2), 1134), j != a)
        for j in range(1, z+1):
            window(stage(2*g+j+1, 2*g, 293+15*(g+1), 409), j == z)
        for j in range(1, w+1):
            window(stage(5*g+j, 3*g, 795+15*(3*g-z+j+1), 1134), j != w)

        big, small = divmod(i, period)
        out = r + d*(1+small//(5*g-1))
        drift = d*big*(2 if visit else 1)
        for t in range(i+1):
            gear = t//period+(a*t+c)//(d*period)
            s = out+(2*d-1)*t+d*(4*gear)
            probe = plus(y, frame(s+drift, period*(s+d*big)+d*t))
            window(probe, t != i)

        turns, remainder = divmod(n, period)
        base = s+d*(1+remainder//(5*g-1))
        length = base+d*(big+turns)
        pulses = period*length+d*(i-n)
        x = plus(x, frame(length, pulses))
        y = plus(y, frame(base+drift, pulses))
        pairs.append((x, y))
        i = n
    return windows, pairs


def replay(g, lines, initial, steps, *, backend="auto"):
    cells, target = plan(g, lines, initial, steps)
    row = periodic(g, lines, len(lines)*initial)
    engine, bits = sample(row, list(cells), backend)
    raw = {p: int(v) for p, v in zip(cells, bits)}
    if raw != cells:
        raise ValueError("physical sample mismatch")
    actual = trial(g, len(lines), raw.pop, steps)
    if raw or actual != target:
        raise ValueError("missed a physical sample or endpoint")
    return engine, len(cells), max(t for t, _, _ in cells), actual


if __name__ == "__main__":
    for case in [(5, ((3, 1),), 1, 1), (6, ((4, 1), None), 0, 2)]:
        print(case, replay(*case), flush=True)
