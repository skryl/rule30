"""Literal Queue heads and local phase tests in one Rule 30 orbit.

Each panel is calibrated from its program and command count alone.
A user of the panel must still identify legal launch times and sites.
Costs grow exponentially with the number of slots and header length.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import Origin, raw_origin, tap
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


def _patch(q, r, when, value):
    """Fix the bit seen at moving ray r after when ordinary ticks."""
    older = int(cone(q.row, r, q.right)[::-1], 2)
    updated = older ^ ((evolve(older, when) ^ value) & 1)
    data = f"{updated:0{q.right-r}b}"[::-1]
    return Origin(Row(data, r, LEFT), q.edge, q.right, q.period)


@dataclass(frozen=True)
class Panel:
    clock: Origin
    slots: tuple[int, ...]

    def encode(self, word):
        """Only the launch rank, reduced modulo the panel period, is used."""
        n = len(self.slots)-1
        m = launch(0, word) % (1 << (3*n+4))
        data = self.clock.row.data
        y = evolve(int(data[::-1], 2), self.clock.period*m)
        return Row(f"{y:0{len(data)}b}"[::-1], self.clock.row.start, LEFT)

    def read(self, row, command, strobes):
        """Read the physical head and its selected neighbor at a supplied event."""
        if not 0 <= command < len(self.slots) or strobes < 0:
            raise ValueError("invalid command or negative age")
        r = self.slots[command]
        y = int(cone(row, r-2, self.clock.right)[::-1], 2)
        y = evolve(y, self.clock.period*strobes)
        b = y >> 2 & 1
        return b, y >> b & 1


def panel(program, n, rule):
    """Prepare commands 0 through n. rule(i,b) takes an index and head digit."""
    if n < 0:
        raise ValueError("negative bound")
    q = raw_origin(program)
    sites = []
    for i in range(n+1):
        r = tap(q, 3*i+1)
        high = q.period*launch(3*i, "1")
        low = q.period*launch(3*i, "0")
        q = _patch(q, r, high, 1)
        q = _patch(q, r-1, high, rule(i, 1))
        q = _patch(q, r-2, low, rule(i, 0))
        sites.append(r)
    return Panel(q, tuple(sites))


def marked(program, n, phase):
    if not 0 <= phase < len(program.rules):
        raise ValueError("phase outside program")
    return panel(program, n, lambda i, b: b and i % len(program.rules) == phase)
