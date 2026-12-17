"""Replay every write on a shortened, continuously monitored physical line.

This independently tests the gate chain and receiver. The shortened
installation starts at the gate stage and omits the Binary source clock.
"""
from itertools import product

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.parity.queue_veto_parity import walk
from research.general.rule30.rule30 import Row, binary


def layout(label):
    """Install a finite train. Reconstruct the western columns backwards."""
    label = binary(label) or "0"
    b, n = int(label[0]), len(label)-1
    gates = label[1:]+"0"
    edge, release = 16*(n+1), 9*n+10
    flight = n+7
    cut, date = -2*flight, release+flight
    links = date+1
    origin = 41*links+31
    offset = origin-date-cut
    floor = -41*(13-(PHASE+links-date) % 13)
    state = (3-b) << (edge-cut)
    for i in range(edge-1, cut-1, -1):
        if i < 0:
            tick, goal = release-1, 1
        else:
            k = (edge-i-1)//16
            tick = 9*k
            goal = ((24652+128*int(gates[k])) >> (i % 16)) & 1
        if (walk(state, tick) >> (i-cut)) & 1 != goal:
            state |= 1 << (i-cut)
    # Time runs from the latest bit (index zero) to the earliest.
    x, a, c = state, 0, 0
    for _ in range(date+1):
        a, c = 2*a+(x & 1), 2*c+((x >> 1) & 1)
        x = walk(x, 1)
    mask = (1 << (date+1))-1
    plate = f"{STOCK:030b}"
    west = wall(PHASE)
    lower = []
    for i in range(origin-date-floor-1+533):
        final = int(plate[i] if i < 30 else west[(i-30) % 533])
        column = ((a | c) & ~1) | final
        power = 1
        while power <= date:
            column = (column ^ (column << power)) & mask
            power *= 2
        a, c = column, a
        lower.append(str(column >> date))
    if "".join(lower[-533:]) != wall(0):
        raise AssertionError("misaligned western tail")
    patch = "".join(lower[:-533][::-1])+f"{state:b}"[::-1]
    row = Row(patch, floor+1, wall(0), "0")
    sites = [(0, offset+edge)]
    for k in range(n):
        i = offset+edge-7*k-7
        sites.extend(((9*k+2, i), (9*k+9, i)))
    return row, sites, date, origin, date+72+129*links


def replay(label, pattern, backend="auto"):
    """The native runner observes a write before applying its optional flip."""
    label = binary(label) or "0"
    row, sites, date, origin, due = layout(label)
    if len(binary(pattern)) != len(sites):
        raise ValueError("one bit per intervention")
    flips = [site for site, p in zip(sites, pattern) if p == "1"]
    windows = [(t, j, 1) for t, j in sites]+[(date, origin-30, 31)]
    mode, rows = sample(row, windows, backend, flips=flips)
    state = 1-int(label[0])
    if int(rows[0]) != state:
        raise AssertionError("bad selector")
    state ^= int(pattern[0])
    for k, p in enumerate(label[1:]):
        i = 1+2*k
        state ^= int(p) ^ int(pattern[i])
        if rows[i] != p or int(rows[i+1]) != state:
            raise AssertionError("incorrect gate write")
        state ^= int(pattern[i+1])
    flag = 1-state
    if int(rows[-1][::-1], 2) != STOCK+(flag << 30):
        raise AssertionError("wrong contact")
    _, hit = first(row, "01", due+15, backend, flips=flips)
    if hit != (None if flag else due):
        raise AssertionError(("stationary report", label, pattern, hit))
    return mode, "".join(rows[:-1]), flag, hit


def survey(n, backend="auto"):
    if n < 0:
        raise ValueError("negative suffix length")
    runs = 0
    for word in product("01", repeat=n+1):
        for switches in product("01", repeat=2*n+1):
            mode, _, _, _ = replay("".join(word), "".join(switches), backend)
            runs += 1
    return mode, runs


if __name__ == "__main__":
    for n in range(3):
        print("suffix", n, *survey(n))
