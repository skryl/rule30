"""One-cell physical windows within an iterated-logarithm history.

Fix the strobe exponent b and a nonnegative integer m. The rank-zero
branch is essential. The first nontrivial group starts at a timestamp
whose binary length already exceeds 2**64. The relative functions also
support testing without constructing this absolute timestamp.
"""

from research.track_flag.recall.track_flag_recall import date, marker, scheduled, verify
from research.track_flag.slate.track_flag_slate import enabled, log2, ray_at, span
from research.track_pair_read.overview.track_pair_read_serial import panel


def logs(m, t):
    if min(m, t) < 0:
        raise ValueError("negative logarithm argument")
    for _ in range(m):
        if not t:
            break
        t = log2(t)
    return t


def group(e):
    return 1 << log2(e)


def split(b, k, elapsed):
    """Slot and local time given ticks since the current group began."""
    shift = b+48*k
    slot = min(k-1, elapsed >> shift)
    return k+slot, elapsed-(slot << shift)


def clock(b, m, t):
    if min(b, m, t) < 0:
        raise ValueError("negative clock argument")
    rank = log2(logs(m, log2(t >> b)) >> b) >> 6
    if rank == 0:
        return 1, 0
    k = group(rank)
    power = 1 << (b+64*k)
    for _ in range(m):
        power = 1 << power
    return split(b, k, t-(1 << (b+power)))


def relative(b, e, u):
    """Offset from the right-moving frame at slot (e,u)."""
    start = date(b, e) if enabled(b, e) else 3 << (b+16*(e+1))
    return ray_at(b, e, u-start)


def address(b, m, t):
    e, u = clock(b, m, t)
    if u == 0:
        return t-2-2*span(e)
    return t+relative(b, e, u)


def appointments(b, e, u, j):
    """For a final slot e at local time u, return lookback distances.

    The first distance points to T-4 of slot j and the second to F+6.
    All slots in one active proposal have the same group.
    """
    if j > e or group(j) != group(e):
        raise ValueError("epoch outside group")
    age = ((e-j) << (b+48*group(e)))+u-date(b, j)
    return age+4, age-span(j)-6


def query(program, m, t, observe, r=0):
    """Recover a single answer from observations on this path at or after r.

    The observer can access the previously sampled raw bit at absolute
    tick i via observe(i). No scheduled payload is passed to the checker.
    """
    if min(m, t, r) < 0:
        raise ValueError("negative query argument")
    if t < r+logs(m+1, r):
        return False
    b = log2(panel(program).P)
    e, u = clock(b, m, t)
    if scheduled(b, u) != e:
        return False

    def read(j):
        old, last = appointments(b, e, u, j)
        ok = marker(observe(i) for i in range(t-old, t-last-2))
        return ok, observe(t-last) if ok else None

    return verify(program, e, read)
