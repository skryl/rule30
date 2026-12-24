"""Check a position-tolerant enable and read the direction at the turn.

The long examples use exact arithmetic with periodic table entries.
The short native replay follows one Rule 30 row on a reduced test bank.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell import (
    BACK, GATE, LANES, PIN, data, decode, departure, film, jump, marker,
    plus, rates, wall,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def allow(p, coarse):
    return p.time//coarse <= (370275*(p.rays//543348))//coarse


def wide(p, d):
    return p.time <= 370275*(p.rays//543348)+13500*d


def pin(p):
    return p.time, 408+p.time-p.rays-PIN.rays, 1


def seek(p, enabled, read):
    """The same one-stride move until an enabled pin goes high."""
    while not (enabled(p) and read(pin(p)) == "1"):
        p = plus(p, BACK)
    return p


def hear(p, period, read):
    """Direction index from the first low after an enabled high."""
    for h in (2, 3, 18, 12, 6):
        p = plus(p, wall(period))
        if read(pin(p)) == "0":
            return h
    raise ValueError("missing direction")


def check(d, i, j, n, h, early=8):
    """Check a padded transition without traversing its long straight runs."""
    if (d < 882 or d%882 or i > j or i < 1 or j%147 != 21 or n%147 != 21
            or h not in LANES or not 0 <= early <= 900*d):
        raise ValueError("invalid transition")
    t = 24000*d
    p = 42*t
    beta, charge, stride = rates(d)
    base = stride-20
    q, r = divmod(j, d)
    a = 42*d//h
    b = n-a*q
    lane, delay = marker(d, r, a, b)
    hit = beta*j-charge*i
    offset = hit+stride*delay
    if lane != h or decode(d, (offset+h)%charge) != (r, delay, h):
        raise RuntimeError("bad programmed pulse")
    source = wall(offset, charge*i-40*delay)
    marked = plus(source, wall(h, -2*h))
    k = beta*j+(base-20)*delay
    turn = plus(marked, wall(k-h, -2*(k-h)))
    f, rem = divmod(turn.rays, 543348)
    if rem or f%p or (f//p)%7 != h%7 or turn != wall(f, -f):
        raise RuntimeError("wrong phase")
    seen = {}
    for delta in range(early+1):
        near = wall(f-delta, -f+2*delta)
        label, group, _ = decode(d, (f-delta)%charge)
        if delta and group < 1152*d:
            raise RuntimeError("gap not quiet")
        seen[pin(near)] = str(int(not group and label%7 > 1))
    first = wall(f-early, -f+2*early)
    if seek(first, lambda u: wide(u, d), seen.pop) != turn or seen:
        raise RuntimeError("beacon missed")
    for m in range(1, h%7):
        label, group, _ = decode(d, (f+6*p*m)%charge)
        if group or not label%7:
            raise RuntimeError("not a dummy slot")
        seen[pin(plus(turn, wall(6*p*m)))] = str(int(label%7 > 1))
    way = hear(turn, 6*p, seen.pop)
    if way != h or seen:
        raise RuntimeError("wrong recovered direction")
    skip = 2*base
    hop = departure(way)
    last = plus(turn, wall(6*p*(h%7-1)))
    start = plus(plus(turn, wall((21-way)*skip, way*skip)), GATE)
    jump(last._replace(rays=last.rays+PIN.rays), start)
    count = (n-1)*skip
    result = plus(start, wall(count*(hop.rays//543348), count*way))
    if result != plus(wall(beta*n-charge*i, charge*i), GATE):
        raise RuntimeError("missed successor")
    return delay, f, way


def replay(backend="auto"):
    """Test a compressed return followed by three receiver pins."""
    bits = (0, 0, 1, 1, 1, 0)
    row = Row(data(4), 408, film(3, bits))
    points = [wall(k, 2-min(2*k, 4)) for k in range(len(bits))]
    cells = [pin(p) for p in points]
    name, values = sample(row, cells, backend)
    if values != list("001110"):
        raise RuntimeError("wrong raw pin sequence")
    seen = dict(zip(cells, values))
    turn = seek(points[0], lambda p: wide(p, 1), seen.pop)
    h = hear(turn, 1, seen.pop)
    if turn != points[2] or h != 18 or seen:
        raise RuntimeError("wrong turn or lane")
    return name, cells[-1][0], "".join(values), h


if __name__ == "__main__":
    print(replay())
