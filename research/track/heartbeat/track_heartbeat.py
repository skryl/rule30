"""Explicit finite bounds for stationary tests between two periodic columns."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def deadline(a, b, period, onset=0):
    """Exclusive bound when vertical columns a and b have the given period."""
    if b <= a or period <= 0 or onset < 0:
        raise ValueError("ordered sites, positive period and nonnegative onset required")
    return onset+(period << (b-a-1))


def horizon(a, b, z, p, q, onset=0):
    """Inclusive deadline for the later sample, with leftmost black cell z."""
    if min(p, q) < 1 or onset < 0:
        raise ValueError("positive periods and nonnegative onset required")
    bound = deadline(a, b, p*q, max(onset, z-b))
    return 2*bound+b-1-z


def witness(row, first, second, site, p, q, warm=(0, 0), backend="auto"):
    """Sample two installations from one master and find a late disagreement.

    Use small ages and periods here.  The proved bound grows exponentially
    in the gap in ages.  Return age and both installation-relative ticks.
    """
    if min(first, *warm) < 0 or first >= second or len(warm) != 2:
        raise ValueError("ordered ages and two nonnegative warm-ups required")
    if "1" in row.left or "1" not in row.data:
        raise ValueError("expected a white west tail and a black patch bit")
    z = row.start+row.data.index("1")
    a, b = site+first, site+second
    start = max(first+warm[0], second+warm[1])
    end = horizon(a, b, z, p, q, start)
    mode, strip = sample(row, [(t, a, b-a+1) for t in range(start, end+1)], backend)
    for j, cells in enumerate(strip):
        for age, period, col in ((first, p, 0), (second, q, -1)):
            if j >= period and cells[col] != strip[j-period][col]:
                return mode, age, start+j-period-age, start+j-age
    raise AssertionError("no disagreement by the two-column horizon")


def controls(age, dates, site, east, period, onset):
    """Select two known live starts and return their sites and search bound."""
    low = age+max(east-site, 0)
    high = dates(low)+1
    first, second = dates(low), dates(high)
    if age < 0 or first < low or second < high:
        raise ValueError("the control dates must majorize the parameters")
    if min(period(low), period(high)) < 1 or min(onset(low), onset(high)) < 0:
        raise ValueError("invalid trace schedule")
    left, right = site+first-age, site+second-age
    start = max(first+onset(low), second+onset(high))-age
    return left, right, deadline(left, right, period(low)*period(high), start)


def orbit(word, backend="auto"):
    """Check the repeated west half on a small spatially periodic sample."""
    if not word or set(word)-set("01"):
        raise ValueError("expected a nonempty binary ring")
    x = Row("", left=word[::-1], right=word)
    n = len(word)
    seen = {}
    u = word
    while u not in seen:
        seen[u] = len(seen)
        u = "".join(str(int(u[i-1]) ^ (int(u[i]) | int(u[(i+1) % n]))) for i in range(n))
    onset = seen[u]
    period = len(seen)-onset
    bound = deadline(0, n, period, onset)
    mode, rows = sample(x, [(t, -2*n, 3*n+1) for t in range(2*bound+1)], backend)
    interior = {}
    for t in range(onset, bound+1, period):
        state = rows[t][2*n+1:-1]
        if state in interior:
            s = interior[state]
            if rows[s:s+bound+1] != rows[t:t+bound+1]:
                raise AssertionError((s, t, word))
            return mode, s, t, bound
        interior[state] = t
    raise AssertionError("pigeonhole bound exceeded")


if __name__ == "__main__":
    print("example control dates", controls(3, lambda i: i+2, 0, 1, lambda i: 2, lambda i: 0))
    print("repeat interval", *orbit("001110"))
