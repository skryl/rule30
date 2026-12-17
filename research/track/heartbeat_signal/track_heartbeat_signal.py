"""Check finite raw-pin return bounds on exact stationary light cones."""
from bisect import bisect_left

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def stretch(site, edge, start):
    return 2*start+max(0, site+2-edge)


def windows(row, site, start, backend="auto"):
    """Check both sharper inclusive deadlines after the left edge passes."""
    if "1" in row.left or "1" not in row.data:
        raise ValueError("need blank western tail and a black cell in the patch")
    z = row.start+row.data.index("1")
    if start < 0 or z >= site+start:
        raise ValueError("start after the leftmost black cell crosses the site")
    low = stretch(site-1, z, start)+1
    high = stretch(site, z, stretch(site, z, start))
    mode, trace = sample(row, [(t, site, 1) for t in range(start, high+1)], backend)
    if "0" not in trace[:low-start+1] or "1" not in trace:
        raise AssertionError((site, start, trace))
    return mode, start+trace.index("0"), start+trace.index("1")


def outside(dates, t, radius):
    """True if no supplied date is within radius of t. Dates must be sorted."""
    if radius < 0:
        raise ValueError("negative radius")
    k = bisect_left(dates, t-radius)
    return k == len(dates) or t+radius < dates[k]


if __name__ == "__main__":
    for s in (1, 8, 64):
        print("start", s, "backend and next low/high", *windows(Row("11", -1), 0, s))
