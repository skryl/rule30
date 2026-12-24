"""A rigid shape reproduces the complete signed payment protocol.

The only changing quantity in the synthetic field is the position of
the shape. It moves periodically. The observer still uses unbounded
distances. Its calls alone determine which bits of Rule 30 to replay.
"""

from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    bank, install,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_route import (
    trial,
)
from research.general.orbits.orbits import sample


def advance(d, b, t):
    """Ray distance into a single record with preset d and incoming rear b."""
    wait = 780+15*(b == 0)
    lag = 5*(b != 0)
    return t+min(t, 1120-wait)+min(max(0, t-wait-lag), 6606+547*d)


def offset(g, w, r):
    """Time of record r's front low, measured relative to a slot start."""
    if r <= w:
        return 14865*r
    return 14850*r+1140*g+15*max(r-g, w+1)


def slot(g, w, t):
    """Ray at local tick t. Search the record index without expanding the slot."""
    lo, hi = 0, 2*g
    while hi-lo > 1:
        mid = (lo+hi)//2
        if offset(g, w, mid) <= t:
            lo = mid
        else:
            hi = mid
    r = lo
    b = 0 if r <= w else max(0, g+w+1-r)
    d = g if r == w else 0
    start = 21796*r + (1687*g if r > w else 0)
    return start+advance(d, b, t-offset(g, w, r))


@dataclass(frozen=True)
class Shape:
    g: int
    punches: tuple
    delay: int

    @classmethod
    def load(cls, g, lines, i):
        punches = bank(lines)
        if i < 0 or max(punches) >= g or g < len(punches):
            raise ValueError("negative input or insufficient signed slot width")
        return cls(g, punches, 15*(2*g+1)*i)

    def edge(self, t):
        q, local = divmod(t-self.delay, 30855*self.g)
        w = self.punches[q % len(self.punches)]
        return t+407-45279*self.g*q-slot(self.g, w, local)

    def read(self, window):
        tick, x, width = window
        if width != 1:
            raise ValueError("expected one sample per request")
        edge = self.edge(tick)
        return int(x <= edge or x == edge+7)


def compare(g, lines, i, *, backend="auto"):
    shape = Shape.load(g, lines, i)
    requests = {}

    def read(p):
        requests[p] = shape.read(p)
        return requests[p]

    outcome = trial(g, len(lines), read)
    windows = sorted(requests)
    engine, bits = sample(install(g, lines, i), windows, backend)
    physical = dict(zip(windows, map(int, bits)))
    if physical != requests or trial(g, len(lines), physical.__getitem__) != outcome:
        raise ValueError("signed trajectory mismatch")
    return engine, len(windows), windows[-1], outcome


if __name__ == "__main__":
    for pay in (0, 1):
        print(pay, compare(4, ((0, pay), None), 0), flush=True)
