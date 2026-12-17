"""Boolean formulas and first-HALT schedules at a stationary five-state pin."""
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import literal
from research.double_tape_pent.report.double_tape_pent_report import patch
from research.double_tape.quad_report.double_tape_quad_report import WIDTH, detector
from research.general.orbits.orbits import sample
from research.two.barrington import two_barrington
from research.two_reach.first import two_reach_first

START = (0, 0, 0, 1, 0, 1)
PERIOD = 6201
PIN = -249


def formula(f, value):
    """Cycle b takes logical state 3 to 0. Request via the station header."""
    return tuple(int(value(p[1])) if isinstance(p, tuple) else p
                 for p in two_barrington.script(f, cycle=2))


def schedule(table, pc, x, y, horizon):
    script, stops = two_reach_first.schedule(len(table), pc, horizon)
    return (START + two_reach_first.issue(script, table, x, y),
            tuple(len(START)+n for n in stops))


def global_stage(table, pc, x, y, stage):
    """Emit one stage only, preceded by the initialization at stage zero."""
    if stage < 0:
        raise ValueError("negative stage")
    script = two_reach_first.global_pins(stage)
    return ((START if stage == 0 else ()) +
            two_reach_first.global_issue(script, table, pc, x, y))


def install(bits, wanted=True, *, full=True, backend="auto"):
    if wanted not in (False, True):
        raise ValueError("expected a Boolean request")
    return patch([literal(b) for b in bits], 4 if wanted else 0, full=full, backend=backend)


class Trace(NamedTuple):
    original: tuple[int, ...]
    low: tuple[bool, ...]
    hit: bool


def replay(bits, wanted=True, *, override=None, full=False, backend="auto"):
    """Sample raw programmed bits before any changes, state-zero after each
    return, and the whole delimiter at its only possible firing date.
    """
    bits = tuple(bits)
    goal = bits if override is None else tuple(override)
    if len(goal) != len(bits) or any(b not in (0, 1) for b in goal):
        raise ValueError("override must be a bit per command")
    report = install(bits, wanted, full=full, backend=backend)
    flips, windows = [], []
    for i, (old, new) in enumerate(zip(bits, goal)):
        t = PERIOD*i+533
        windows.extend(((t, PIN, 1), (PERIOD*(i+1), -2, 1)))
        if old != new:
            flips.append((t, PIN))
    windows.append((report.date, -WIDTH, WIDTH))
    raw = sample(report.row, windows, backend, flips=flips)[1]
    return Trace(tuple(int(c) for c in raw[:-1:2]), tuple(c == "0" for c in raw[1::2]),
                 raw[-1] == detector(backend))
