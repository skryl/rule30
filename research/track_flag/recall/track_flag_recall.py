"""Sparse retrospective queries on the Solo path.

The full query uses only physical data from prescribed one-cell windows.
The recent variant takes its packet bits directly from the public clock.
Both need retrospective access to the requested samples, or a listener
that collected them while the orbit ran.
"""

from research.track_flag.slate.track_flag_slate import Buffer, enabled, log2, query as first_row, signal, span, ticket
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_pair_read.single.track_pair_read_single import Reader as Marker


def limits(t):
    """Upper bounds on full-query, single-window and total archive samples."""
    n = log2(t)
    size = 3*n//8
    return log2(n)*(size+11), size+10, (n//16+1)*(size+11)


def date(b, e):
    """Absolute date of an enabled trial. Large epochs may be impractical."""
    return ((3 << (16*(e+1)))-1-first_row(e)) << b


def scheduled(b, t, r=0, recent=False):
    """Return the final epoch of the current block on a possible report."""
    if min(b, r, t) < 0:
        raise ValueError("negative tick or strobe exponent")
    e = max(0, (log2(t >> b) >> 4)-1)
    if not enabled(b, e):
        return None
    n, _, slot = ticket(e)
    if slot+1 != 16*n*n or t != date(b, e)+span(e)+6:
        return None
    if recent:
        return e if r+3*log2(r)//8+13 <= t else None
    return e if r <= 1 << (b+16*(e-slot+1)) else None


def marker(bits):
    """Report at the very last tick of T-4 through F+3."""
    sensor = Marker()
    last = False
    for bit in bits:
        last = sensor.read(bit)
    return last


def verify(program, e, read, recent=False):
    """Evaluate a block ending at e. Each read returns marker and payload."""
    n, _, slot = ticket(e)
    if slot+1 != 16*n*n:
        raise ValueError("expected the final epoch of a block")
    if recent and not read(e)[0]:
        return False
    buffer = Buffer(program)
    hit = False
    for j in range(e-slot, e+1):
        if recent:
            hit = buffer.push(signal(j))
        else:
            match, bit = read(j)
            hit = buffer.push(bit) if match else False
    return hit


def query(program, t, observe, r=0, recent=False):
    """Observe at absolute ticks. The callback returns the Solo path bit."""
    b = log2(panel(program).P)
    e = scheduled(b, t, r, recent)
    if e is None:
        return False

    def read(j):
        start = date(b, j)
        end = start+span(j)
        ok = marker(observe(i) for i in range(start-4, end+4))
        return ok, observe(end+6) if ok and not recent else None

    return verify(program, e, read, recent)
