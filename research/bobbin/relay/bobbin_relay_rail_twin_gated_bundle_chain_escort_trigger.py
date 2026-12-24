"""Single-cell firing of an entire return path.

The two finite native checks use small address banks. The first checks a
stationary activation timeline on periodic stock. The second loads a
compact two-frame program with simultaneous spatial activation pins,
clock reads and a later co-located stop on the original Rule 30 orbit.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import block, data
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import tap
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch import (
    View, ZERO, plus, point,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def address(d, r, a, b):
    if not (0 <= r < d and 0 <= a < 64*d and 0 <= b < 64*d):
        raise ValueError("command exceeds its address range")
    return 15*(1+r+d*(a+64*d*b))


def width(d):
    return 15*d*(64*d)**2+2


def frame(g, chosen):
    """Emit one isolated rear hit and three compensation slots."""
    if not 0 <= chosen <= g-2:
        raise ValueError("no room for the rear hit")
    cells = [0]*(8*g)
    cells[chosen] = 1
    cells[g] = g-1
    cells[2*g:2*g+2] = [1, g-1]
    cells[4*g] = cells[6*g] = g
    return cells


def film(g, choices):
    words = []
    for c in choices:
        rear = gain = 0
        for preset in frame(g, c):
            words.append(block(preset, rear > 0)[::-1])
            gain += rear == 0
            rear = rear-1 if rear else preset
        if rear or gain != 5*g-1:
            raise RuntimeError("inconsistent compensation")
    stock = "".join(words)
    if len(stock) != 181116*g*len(choices):
        raise RuntimeError("incorrect frame width")
    return stock


def record(g, choices, i):
    if i < 0 or i%len(choices):
        raise ValueError("expected nonnegative phase-zero input")
    return Row(data(i), 24022, film(g, choices))


def snapshots(g, choices):
    row = record(g, choices, 0)
    for r, chosen in enumerate(choices):
        origin = 408-181116*g*r
        bits = [row[origin-21796*k] for k in range(g-1)]
        if sum(bits) != 1 or not bits[chosen]:
            raise RuntimeError("wrong active pin")
        yield bits


def timeline(g=32, choices=(0, 15, 30), backend="auto"):
    left = film(g, choices)
    right = left[::-1]
    probes = [(326940*j, 408, 1) for j in range((g-2)//15+1)]
    for r, chosen in enumerate(choices):
        if chosen%15:
            raise ValueError("expected a multiple of fifteen")
        row = Row("", 24022+181116*g*r, left, right)
        name, bits = sample(row, probes, backend)
        if bits.count("1") != 1 or bits[chosen//15] != "1":
            raise RuntimeError("missing or extra stationary pulse")
        yield name, probes[-1][0], "".join(bits)


def clock(g, d, read):
    """The only moving path which is sensitive to cells during flight."""
    step = point(g, d, 1, 0)
    p = plus(ZERO, View(step.time, step.rays-23614))
    while read(tap(p)):
        p = plus(p, step)
    step = point(g, d, 0, 1)
    p = plus(p, View(step.time, step.rays+23614))
    while True:
        yield p
        p = plus(p, step)


def trigger(g, d, r, a, b, pin, read):
    """Take the specified ray on a single raw high. No other test."""
    if not read((0, 408-21796*pin, 1)):
        return
    p = point(g, d, r, b)
    step = point(g, d, d, a)
    while True:
        yield p
        p = plus(p, step)


def meet(f, g):
    p, q = next(f), next(g)
    while p != q:
        if p.time <= q.time:
            p = next(f)
        else:
            q = next(g)
    return p


def replay(backend="auto"):
    """Compact two-frame address assignment 1 = (0,4,1), 0 = stop."""
    g, d, i, n = 3, 2, 2, 5
    on = (0, 408-21796, 1)
    cells = {tap(ZERO): 0, on: 1}
    for k in range(1, i+1):
        dt = 15*((8229*g-1)*(d-1)*k+k)
        site = 24022+dt-181116*g*(d-1)*k
        cells[(dt, site, 1)] = int(k < i)
    span = (d-1)*i+n
    t = 15*((8229*g-1)*span+i-n)
    goal = (t, 408+t-181116*g*span, 1)
    cells[goal] = 1
    cells[(t, goal[1]-21796, 1)] = 0
    name, bits = sample(record(g, (1, 0), i), list(cells), backend)
    raw = {p: int(bit) for p, bit in zip(cells, bits)}
    if raw != cells:
        raise RuntimeError("unexpected launch, clock or meeting sample")
    high = raw.pop(tap(ZERO))
    p = meet(clock(g, d, raw.pop), trigger(g, d, 0, 4, 1, 1, raw.pop))
    if high or tap(p) != goal or not raw.pop(tap(p)) or raw.pop((t, goal[1]-21796, 1)) or raw:
        raise RuntimeError("incorrect arrival or unused samples")
    return name, len(cells), goal


if __name__ == "__main__":
    for event in timeline():
        print(event, flush=True)
    print(replay(), flush=True)
