"""Westbound transmission on the eight-tick Rule 30 gate."""

from research.coupler.beat.coupler_beat import bit
from research.general.orbits.orbits import sample


def masks():
    """Six-site active strip with a free exterior bit on every tick."""
    active = {3+16*j for j in range(4)}
    out = []
    for t in range(26):
        out.append(sum(1 << x for x in active))
        if t == 25:
            if not all(x % 16 == 3 for x in active):
                raise AssertionError("active interface lost")
            break
        d = 2*t//5
        if d == 2*(t+1)//5:
            if not all(x % 2 == bit(10*t-d) for x in active):
                raise AssertionError(("disturbance escaped left", t))
            expanded = {x+64*b for x in active for b in (0, 1)}
            left = bit(10*t-d-1)
        else:
            expanded = {2*x+bit(10*t-d-1) for x in active}
            left = bit(10*t-d-2)
        active = {((2*x+left) ^ (x | (x >> 1))) % 64 for x in expanded}
    return out


def route(row, cycles, stations, backend="auto", *, veto=False):
    """Sample all westward stations starting with the detector at site 0."""
    if cycles < 1 or stations < 0:
        raise ValueError("expected positive cycles and nonnegative station count")
    end = 8*cycles+25*stations
    width = 10*stations+5
    windows = [(t, 5-width, width) for t in range(end+1)]
    name, lines = sample(row, windows, backend)
    k = next((j for j in range(cycles) if lines[8*j][-1] == "0"), None)
    times = []
    for j in range(stations+1):
        i = 10*(stations-j)
        limit = 8*cycles+25*j
        col = "".join(w[i] for w in lines[:limit+1])
        seen = col.find("00")+1 or None
        if seen != (None if k is None else 8*(k+1)+25*j):
            raise AssertionError((j, k, seen))
        if k is not None and lines[seen-8][i+4] != "0":
            raise AssertionError(("control missed", j))
        times.append(seen)
    if veto:
        if k is None:
            raise ValueError("no control to veto")
        ticks = [(t, 5-width, width) for t in range(times[-1]+8)]
        _, edited = sample(row, ticks, backend, flip=(8*k, 4))
        for j, t in enumerate(times):
            if "00" in "".join(w[10*(stations-j)] for w in edited[:t+8]):
                raise AssertionError(("early diagnostic pair", j))
    return name, k, times


def upstream(row, k, backend="auto"):
    """Trace the exact earlier reports implied by a late first low."""
    if k < 4:
        raise ValueError("at least four quiet rounds required")
    h = (k-4)//5
    end = 8*(k+1)
    name, lines = sample(row, [(t, 0, 10*h+5) for t in range(end+1)], backend)
    if "".join(line[4] for line in lines[::8][:k+1]) != "1"*k+"0":
        raise ValueError("wrong first low")
    times = []
    for j in range(h+1):
        site = 10*j
        t = end-25*j
        for s in range(15*j, t):
            if int(lines[s][site]) != bit(site-1+10*s):
                raise AssertionError(("earlier break", site, s))
        if (lines[t-8][site+4], lines[t-1][site], lines[t][site]) != ("0", "0", "0"):
            raise AssertionError(("late transition", site, t))
        times.append(t)
    return name, times
