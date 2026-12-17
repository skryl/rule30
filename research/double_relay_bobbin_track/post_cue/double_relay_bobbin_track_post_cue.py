"""A self-timed receiver at site −884. No hop count enters listen()."""
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_chime.courier.track_chime_courier import SITE, prepare

HOP = 64360
WAIT = 22148
RETRY = 68144


def first_break(column, armed=0):
    """First completion after the start of monitoring, or None."""
    if armed < 0 or set(column) - {"0", "1"}:
        raise ValueError("expected a raw binary column and nonnegative arming time")
    for s in range(armed, len(column)-2*HOP):
        a, b = column[s], column[s+HOP]
        c, d = column[s+HOP+1], column[s+2*HOP]
        if int(c) != (int(a) ^ (int(b) | int(d))):
            return s+2*HOP
    return None


@dataclass(frozen=True)
class Message:
    cue: int
    time: int
    bit: int


def listen(column, armed=0, retry=0):
    """Read one copy. None means that the observation ended too soon."""
    if retry < 0:
        raise ValueError("nonnegative retry required")
    cue = first_break(column, armed)
    if cue is None:
        return None
    pos = cue+WAIT+RETRY*retry
    return Message(cue, pos, int(column[pos])) if pos < len(column) else None


def trace(row, last, backend="auto", flips=()):
    """Acquire every ordinary tick at just one site."""
    points = ((t, SITE, 1) for t in range(last+1))
    return "".join(sample(row, points, backend, flips=flips)[1])


def flight(u, b, hops=2, *, edit=None, retry=0, east="", armed=0, backend="auto"):
    """Run a finite masked launch. Flips at 2 or 4 act on the real port."""
    if u not in (0, 1) or b not in (0, 1) or hops < 2 or retry < 0:
        raise ValueError("two bits, at least two hops and nonnegative retry required")
    if edit not in (None, 2, 4):
        raise ValueError("edit the permit or the payload")
    west = prepare(hops, 0, backend)
    x = Row(west+f"01{int(u)}0{int(b)}"+east, 160+hops-len(west))
    flips = () if edit is None else ((0, 160+hops+edit),)
    receipt = HOP*hops
    last = receipt+36669+RETRY*retry
    z = trace(x, last, backend, flips)
    got = listen(z, armed, retry)
    bit = (u ^ (edit == 2)) & (b ^ (edit == 4))
    if got != Message(receipt+14521, last, bit):
        raise AssertionError((got, receipt, bit))
    return got


if __name__ == "__main__":
    for u in (0, 1):
        for b in (0, 1):
            print(u, b, flight(u, b))
    print("extra hop and missed copy", flight(1, 1, 3, retry=1, armed=2024))
