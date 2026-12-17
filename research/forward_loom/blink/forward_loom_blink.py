"""Ordinary Rule 30 transitions on supplied legal Queue launches.

The finite signed panel carries the selected phase in the directions
of its transitions. An alternative calibration supplies any unary
head rule on one site, with a zero or one tick lag per command.
"""
from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import Origin, raw_origin, tap
from research.compass.tally.compass_tally import evolve
from research.forward_loom.glass.forward_loom_glass import Panel, _patch
from research.general.orbits.orbits import cone


def _build(program, n, side, value):
    if n < 0:
        raise ValueError("negative command bound")
    q = raw_origin(program)
    slots = []
    for i in range(n+1):
        r = tap(q, 3*i+1)
        low = q.period*launch(3*i, "0")
        high = q.period*launch(3*i, "1")
        q = _patch(q, r, high, 1)
        q = _patch(q, r-1, low, 0)
        q = _patch(q, r-2, high if side else low, int(value(i)))
        slots.append(r)
    return Panel(q, tuple(slots))


def signed(program, n, phase):
    if not 0 <= phase < len(program.rules):
        raise ValueError("phase outside table")
    return _build(program, n, True, lambda i: i % len(program.rules) == phase)


def sample(q, row, i, strobes):
    """Return the actual moving head, then the two consecutive edge samples."""
    if not 0 <= i < len(q.slots) or strobes < 0:
        raise ValueError("invalid command or negative age")
    y = int(cone(row, q.slots[i]-2, q.clock.right)[::-1], 2)
    y = evolve(y, q.clock.period*strobes)
    return y >> 2 & 1, y & 1, evolve(y, 1) & 1


def unary(program, n, f):
    q = _build(program, n, False, lambda i: f(i, 0))
    lag = tuple(sample(q, q.clock.row, i, launch(3*i, "1"))[1] ^ int(f(i, 1))
                for i in range(n+1))
    return q, lag


def inlet(q, word, strobes):
    """Upper field for the final contact. The lower receiver is separate."""
    if strobes < 0:
        raise ValueError("negative age")
    a = Origin(q.encode(word), q.clock.edge, q.clock.right, q.clock.period)
    r = q.slots[-1]
    ticks = a.period*strobes
    a = _patch(a, r-1, ticks, 0)
    a = _patch(a, r-2, ticks, 1)
    return a.row


def geometry(t):
    """Contact site, release site, report tick for a contact on tick t."""
    if t < 0:
        raise ValueError("negative tick")
    return 75362+49464*t, 75361+49464*t, 247002+164530*t
