"""Substitute a periodically moving solid boundary for the charged Rule 30 field.

The table controls the motion within one period. The input controls a
translation. The probes retain their usual dimension-only interface.
"""

from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    bank, install,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_route import (
    trial,
)
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Boundary:
    g: int
    punches: tuple
    delay: int

    @classmethod
    def load(cls, g, lines, i):
        punches = bank(lines)
        if i < 0 or max(punches) >= g:
            raise ValueError("negative input or insufficient width")
        return cls(g, punches, 15*(2*g+1)*i)

    def last_on(self, t):
        """Rightmost one at tick t. Floor division also works before the origin."""
        g = self.g
        q, r = divmod(t-self.delay, 30855*g)
        phase = 15990*g+15*(self.punches[q % len(self.punches)]+1)
        a = 23483*g-phase
        b = 14424*g-a
        ray = 45279*g*q+r+min(r, a)+min(max(0, r-phase), b)
        return t+407-ray

    def read(self, window):
        tick, site, width = window
        if width != 1:
            raise ValueError("one sample per request")
        return int(site <= self.last_on(tick))


def compare(g, lines, i, *, backend="auto"):
    """Plan requests by the wall alone. Replay from the real cells through the next alarm."""
    wall = Boundary.load(g, lines, i)
    requests = {}

    def read(p):
        requests[p] = wall.read(p)
        return requests[p]

    outcome = trial(g, len(lines), read)
    windows = sorted(requests)
    engine, bits = sample(install(g, lines, i), windows, backend)
    physical = dict(zip(windows, map(int, bits)))
    if physical != requests:
        raise ValueError("Rule 30 and moving boundary differ at a requested cell")
    if trial(g, len(lines), physical.__getitem__) != outcome:
        raise ValueError("different probe outcomes")
    return engine, len(requests), windows[-1], outcome


if __name__ == "__main__":
    for pay in (0, 1):
        print(pay, compare(4, ((0, pay), None), 0), flush=True)
