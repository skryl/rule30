"""Calibrate two possible clock rates using one reference exposure.

The small experiment uses physical cells. For sparse tag lengths the
two candidate geometries are symbolic because the panel is enormous.
"""
from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.forward_loom.phase.forward_loom_phase import PERIOD
from research.forward_loom.ratio.forward_loom_ratio import plan


def rates(command, gap):
    if command < 0 or gap <= 0:
        raise ValueError("need a nonnegative command and positive shift")
    shift = 3*command+1 - ((gap & -gap).bit_length()-1)
    if shift < 4:
        raise ValueError("shift must leave four free low bits")
    return 1, 1+(1 << shift)


def calibrate(q, command, tape, gap):
    """Choose by a length reference, without a live input or source run."""
    plain, delayed = rates(command, gap)
    if not 0 <= command < len(q.slots):
        raise ValueError("outside panel")
    stamp = launch(3*command, tape)+gap
    x = int(q.clock.row.data[::-1], 2)
    r = q.slots[command] - q.clock.row.start
    # Only the ray itself and higher rays contribute.
    top = evolve(x >> r, q.clock.period*(stamp % (1 << (3*command+2))))
    return delayed if top & 1 else plain


def options(length):
    """The two exact sparse-tag layouts before the reference bit is known."""
    p = plan(length)
    for m in rates(p.index, p.gap):
        t = PERIOD*m*p.age
        tests = 2*t+1
        pin = 1165 + 24732*tests
        relay = t+1085+80163*tests+4203*t+612
        yield m, t, pin, relay, relay+612
