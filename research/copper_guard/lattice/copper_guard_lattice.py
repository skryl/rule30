"""Finite graph checks for the Wicket inverse-lifting criterion."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.dual.coupler_dual import TABLE, TARGET


def phase_miss(period):
    """Find a mismatch of the target column and a western Flare column."""
    if period <= 0:
        raise ValueError("expected a positive period")
    return next(t for t, c in enumerate(TARGET)
                if int(bit(2 - period + 39*t)) != (c == "0"))


def lifts(code, east, time):
    """Check every inverse square and the existence of each eastern successor.

    code is a string of ternary digits. For each vertex, east and time
    list its spatial and temporal successors respectively. A clock path
    must still be checked using wall().
    """
    states = range(len(code))
    if (set(code) - set("012") or not code or len(east) != len(code)
            or len(time) != len(code)):
        raise ValueError("invalid graph")
    for graph in (east, time):
        if any(j not in states for row in graph for j in row):
            raise ValueError("invalid vertex")
    for i in states:
        if not east[i]:
            return False
        for j in east[i]:
            for s in time[i]:
                if not any(q in east[s] and TABLE[int(code[j])][int(code[q])] == code[i]
                           for q in time[j]):
                    return False
    return True


def wall(code, time):
    """Is there an infinite time path printing the target, from phase zero?"""
    candidates = [{v for v, c in enumerate(code) if c == label}
                  for label in TARGET]
    while candidates[0]:
        remaining = [{v for v in vertices
                      if any(u in candidates[(t + 1) % len(TARGET)] for u in time[v])}
                     for t, vertices in enumerate(candidates)]
        if remaining == candidates:
            return True
        candidates = remaining
    return False
