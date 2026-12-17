"""Finite checks of the transmission and loss criteria.

The small terminal test deliberately contrasts extinction along
the fastest westward diagonal with a slower Canal delivery.
The full live Siren orbit is a Lean result.
"""
from dataclasses import dataclass

from research.copper_guard.retry.copper_guard_retry import check
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


def direct(bits, depth):
    """First blocked step on the raw westbound diagonal from bit 2d."""
    if depth < 1 or not 0 <= bits < 1 << (2*depth):
        raise ValueError("expected the 2d bits immediately west of the sender")
    first = depth
    x, y = bits, bits | (1 << (2*depth))
    for j in range(depth):
        r = 2*(depth-j)
        if x >> (r-1) & 1:
            first = min(first, j)
        x ^= (x >> 1) | (x >> 2)
        y ^= (y >> 1) | (y >> 2)
        if (x ^ y) >> (r-2) & 1 != (j < first):
            raise AssertionError("front value disagrees with local blocking bit")
    return first


def margins(n):
    """Check the exact arithmetic used in the protected interval."""
    a = check(n)
    t = a.tick
    back = 20+13*(t//260)
    if (4+back) % 13 != 11 or 41*back <= 2*t:
        raise AssertionError("invalid western phase or cut")
    if 129*(t-back) < 122*t or 123*t >= a.due:
        raise AssertionError("invalid time bound")
    return t, 44*t, 123*t, a.due


@dataclass(frozen=True)
class Delivery:
    mode: str
    first_lost: int
    direct_arrival: int
    slower_arrival: int
    crossed: int


def terminal(links=2, tail="0", backend="auto"):
    """Short station. Both copies evolve autonomously from contact."""
    if links < 0:
        raise ValueError("negative links")
    d = 41*links
    u = d+31
    wall = "".join(str(c >> PHASE & 1) for c in COLUMNS)
    due = 72+129*links
    samples, corridors = [], []
    for b in ("0", "1"):
        x = Row(f"{STOCK:030b}"[::-1]+b+tail, d+1, wall)
        queries = [(t, u-t-1, 2) for t in range(u+1)]
        queries += [(t, 0, u+1) for t in range(due+1)]
        order = sorted(range(len(queries)), key=queries.__getitem__)
        mode, values = sample(x, [queries[i] for i in order], backend)
        vals = dict(zip(order, values, strict=True))
        samples.append([vals[i] for i in range(u+1)])
        corridors.append([vals[u+1+t] for t in range(due)])
        hits = [t for t in range(due+1) if vals[u+1+t][:2] == "01"]
        if hits != ([due] if b == "0" else []):
            raise AssertionError("wrong report")
    for t, (a, b) in enumerate(zip(*samples)):
        if a[0] != b[0] or (a[1] != b[1]) != (t <= 8):
            raise AssertionError("wrong edge trajectory")
        if t <= 8 and int(a[0]) != (t == 8):
            raise AssertionError("first blocking high")
    for p in range(2, u-8):
        first = next((t for t, (a, b) in enumerate(zip(*corridors)) if a[p] != b[p]), None)
        if first is None or first <= u-p:
            raise AssertionError("missing or premature later crossing")
    return Delivery(mode, 9, u, due, u-10)


if __name__ == "__main__":
    for n in (0, 3):
        print("scheduled bounds", margins(n))
    print("short terminal cone", terminal())
