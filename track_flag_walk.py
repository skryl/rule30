"""One-way walk and clockless detector for the two eight-phase compilers.

A fixed interpreter determines the address as a function of t. The detector
does not receive that address. Supply the raw observations at x, x+1, x+2
as the low, middle and high bits of an integer from 0 to 7.
"""

from dataclasses import dataclass

from track_pair_read_clock import clock


def offer(c, e):
    """Return the packed candidate's delay and height, or None to skip it."""
    scale = 16*(c.period+1)
    n = max(0, (e//scale).bit_length()-1)//4
    width = scale << (3*n)
    bits = e//width & ((1 << n)-1)
    mark = (1 << n)+bits
    if e != width*mark:
        return None
    trim = ((mark-1 ^ mark)+1).bit_length()-1
    n, raw = max(0, n-trim), bits >> trim
    height = 1 << (3*n)
    source, length, output = c.packed(n, raw)
    if length > n:
        return None
    delay = height-source-1+(output << (3*(n-length)))
    return delay, height


def date(c, e, request):
    phase = 3 << (16*(e+1))
    if request is not None:
        delay, height = request
        phase += delay-height
    return c.period*phase


def address(program, tick):
    """Time is the only variable argument after fixing the interpreter."""
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    e = max(0, ((tick//c.period).bit_length()-1)//16-1)
    request = offer(c, e)
    t = date(c, e, request)
    m = 4*(e+1)
    first = t-(5 if request is not None else 4)
    lag = 2*m-2 + (first <= tick) + (t-3 <= tick)
    lag += min(6, max(0, (tick+3-t-m)//3))
    return tick-2-lag


def stopped(old, now):
    """True iff no two eastern bits can explain a speed-one arrival."""
    if (now ^ old ^ (old >> 1 | old >> 2)) & 1:
        return True
    if old & 4:
        return not ((now ^ old) & 2)
    return bool((now ^ old) & 2) and not (now & 4)


@dataclass
class Reader:
    """One initial state and nine bits thereafter. No clock or position."""
    old: int | None = None
    recent: int = 0
    armed: bool = False

    def read(self, triple):
        if not 0 <= triple < 8:
            raise ValueError("expected three bits")
        tag = self.old is not None and stopped(self.old, triple)
        start = self.recent & 0b10100 == 0b10100
        data = bool(triple & 3)
        hit = self.armed and data and tag
        self.armed = (start or self.armed) and not data
        self.recent = (self.recent << 1 | tag) & 31
        self.old = triple
        return hit
