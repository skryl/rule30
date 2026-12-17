"""Single-residue phase test on an ordinary Rule 30 panel stream.

The detector is the same three-state one used in track_quorum_triple,
here started in state 2. Calibration sees the program header only.
"""

from functools import lru_cache

from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_quorum.fast.track_quorum_fast import advance
from research.track_quorum.triple.track_quorum_triple import Receiver, scale


@lru_cache(maxsize=64)
def tap(program, rank):
    """First changed moving ray after 2**rank strobes from phase zero."""
    if rank < 0:
        raise ValueError("negative rank")
    q = panel(program)
    width = len(q.header)+64
    while True:
        mask = (1 << width)-1
        x = advance(int(q.header, 2), mask, 1)
        delta = x ^ advance(x, mask, q.P << rank)
        if delta:
            return len(q.header)-(delta & -delta).bit_length()
        width *= 2


def width(period, n):
    return scale(period) << (2*(n//2+1))


def date(period, n, r, i):
    """One appointment per rank from zero to n, inclusive."""
    if not 0 <= i <= n or r < 0:
        raise ValueError("expected 0 <= i <= n and a nonnegative residue")
    size = 1 << (n+1)
    delay = size-r % size
    d = period*(delay + (size//2 if i == n else 0))
    target = 1 if i == n else 2
    return d + (3*i+(target-d) % 3)*width(period, n)


def position(program, n, r, u):
    """The absolute position at ordinary tick u, independent of phase."""
    if min(n, r, u) < 0:
        raise ValueError("negative gate parameter")
    q = panel(program)
    i = u//(3*width(q.P, n))
    active = i <= n and u == date(q.P, n, r, i)
    return u + (tap(program, i) if active else len(q.header))


def replay(program, n, r, phase):
    """Evolve the installed stream through one tick past the terminal read."""
    if min(n, r, phase) < 0:
        raise ValueError("negative gate parameter")
    q = panel(program)
    right = len(q.header)
    reads = {date(q.P, n, r, i): right-tap(program, i) for i in range(n+1)}
    mask = (1 << (1+max(reads.values())))-1
    x = advance(int(q.header, 2) << 1, mask, 1+phase*q.P)
    receiver = Receiver(state=2)
    for u in range(max(reads)+2):
        bit = bool(x >> reads.get(u, 0) & 1)
        yield bit, receiver.read(bit)
        x = (x ^ ((x << 1) | (x << 2))) & mask
