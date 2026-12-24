"""Observe the returned tag command with two moving-probe contacts.

Only this simulator keeps spacetime coordinates and schedules arrivals.
The probes follow fixed or periodic strides and react to local cells or
coincidences. Neither the active slot index nor the tape number is saved
as a variable in the observer.
"""

from itertools import cycle
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return import gate, marker
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_port import (
    View, compact, lag,
)
from research.general.orbits.orbits import sample


def plus(p, d):
    if not 0 <= d.rays <= 2*d.time:
        raise ValueError("nonlocal probe stride")
    return View(p.time+d.time, p.rays+d.rays)


def stride(g, slots, pulses):
    return View(30840*g*slots+15*pulses, 45279*g*slots)


def contact(u, steps, v, strides):
    """Event scheduler. The observers only test simultaneous arrivals."""
    while u != v:
        if u.time <= v.time:
            u = plus(u, next(steps))
        else:
            v = plus(v, next(strides))
    return u


def tap(point):
    return point.time, point.time+408-point.rays, 1


class Result(NamedTuple):
    halt_by_two: bool
    restart: View | None


def follow(g, d, read):
    """On a valid row, terminate at the first empty tape or a new origin."""
    if d < 2 or d % 2 or g < 1:
        raise ValueError("positive size and positive even radix required")
    m = 2*d
    point = View(0, 0)
    past = False
    s = 0
    while read(tap(point)):
        bump = int((s+1) % d == 0)
        point = plus(point, stride(g, 1, 2*g+bump))
        s = (s+1) % m
        past = past or s == 0
    if not past:
        return Result(True, None)

    hop = View(15990*g+30, 23483*g)
    pointer = cycle([stride(g, 1, 2*g)]*(d-1) + [stride(g, 1+m, 2*g+g*m)])
    arm = cycle([stride(g, m, g*m-1)])
    point = contact(hop, pointer, plus(point, hop), arm)
    if not read(tap(point)):
        raise ValueError("missing tape sentinel")
    point = plus(point, View(30, 0))
    empty = not read(tap(point))
    if not empty:
        point = plus(point, View(30, 0))
        while read(tap(point)):
            point = plus(point, View(30, 0))

    point = plus(point, View(780, 1120))
    j = 0
    while not read(tap(point)):
        j += 1
        if j > g:
            raise ValueError("rear exceeds the half-slot")
        point = plus(point, View(14850, 21796))

    # Everything below except coordinates is from the fixed finite table
    # indexed by s in [0,m) and j in [0,g].
    c = s//d
    head_phase = (d//2)*c+(s+1) % (d//2)
    gain = (c+j)//2-1
    if gain < 0 or (c+j) % 2:
        raise ValueError("bad rear width")
    alpha = s+m*c
    beta = g*(s+alpha)+c+j
    dl = g*(4*m-alpha)
    ride = View(30840*dl+15*(4*g*m-beta)-15990*g-780-14850*j,
                45279*dl-23483*g-1120-21796*j)

    pitch = m*(m+1)
    bridge = m*(m-2)
    master = stride(g, 4*m, 4*g*m)
    turn = cycle([stride(g, pitch, g*pitch+g*d+1)])
    chase = cycle([stride(g, bridge, g*bridge-g*d-1)])
    point = contact(master, turn, plus(point, ride), chase)
    pad = stride(g, m*(s+gain+2), g*(s+m*(s+1)+m-head_phase)+(g*d-1)*gain+c)
    return Result(empty, plus(point, pad))


def replay(*, backend="auto"):
    # Cache the raw windows from the same small specimen as the port
    # replay. The observer gets a cell lookup and the program dimensions.
    windows = [gate(0, 2, 2, k) for k in range(5)]
    windows.extend(marker(0, 2, 2, 4, a) for a in range(2))
    windows.extend(lag(marker(0, 2, 2, 4, 1), j) for j in range(3))
    engine, data = sample(compact(), windows, backend)
    cells = {p: int(b) for p, b in zip(windows, data)}
    result = follow(2, 2, cells.pop)
    if cells:
        raise ValueError("unused samples")
    return engine, result


if __name__ == "__main__":
    print(replay())
