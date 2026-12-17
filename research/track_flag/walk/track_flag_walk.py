"""One-way walk and clockless detector for the two eight-phase compilers.

A fixed interpreter determines the address as a function of t. The detector
does not receive that address. Supply the raw observations at x, x+1, x+2
as the low, middle and high bits of an integer from 0 to 7.
"""

from dataclasses import dataclass

from research.track_pair_read.overview.track_pair_read_clock import clock


def ticket(period, e):
    """Decode a label from spare slots once its original base is reached."""
    if not 5 <= e % 16 <= 7:
        return e
    a = e >> 4
    n = max(0, (a & -a).bit_length()-1)
    code = (1 << n) + ((a >> (n+1)) & ((1 << n)-1))
    b = 16*(period+1)*code << (3*n)
    return b if b <= e else e


def revisit(z, i, k):
    """Slot k of label z and alignment i, active at and after its base."""
    from research.track_pair_read.overview.track_pair_read_serial import mark
    if i not in range(3) or k < 0:
        raise ValueError("expected a phase in 0..2 and a nonnegative slot")
    n = len(z)
    code = mark(z)-(1 << n)
    return 16*((2*(code+(k << n))+1) << n)+5+i


def stride(z):
    """Gap in epoch numbers between recurrences of a given alignment."""
    return 32 << (2*len(z))


def following(z, i, e):
    """Next repetition after e. Only used for predicting test dates."""
    d = stride(z)
    first = revisit(z, i, 0)
    return e+1+((first-e-1) % d)


def offer(c, e):
    """Return the packed candidate's delay and height, or None to skip it."""
    e = ticket(c.period, e)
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


def backward(image, width):
    """Recover one earlier moving-frame suffix with zero eastern tail."""
    old = 0
    for j in reversed(range(width)):
        old = old << 1 | ((image >> j & 1) ^ bool(old & 3))
    return old


def replay_empty_trial(program, word, *, route=address, reader=Reader, sites=3):
    """Use the proved phase reduction at the first genuine appointment.

    Only the periodic suffix is needed. At trial time the moving row
    on this suffix equals the header at age P*B(w)+1. Reconstruct the
    preceding six rows, then step every tick through the complete trial.
    """
    from research.compass_queue.overview.compass_queue import body
    from research.compass.tally.compass_tally import evolve
    from research.track_pair_read.overview.track_pair_read_serial import base, panel

    c, q = clock(program), panel(program)
    e = base(c.period, "")
    request = offer(c, e)
    assert request == (0, 1)
    t = date(c, e, request)
    m = 4*(e+1)
    origin = -2-2*m-8
    row = int(q.header[::-1], 2) << -origin
    width = len(q.header)-origin
    age = c.period*body(word)+1-6
    if age >= 0:
        row = evolve(row, age)
    else:
        for _ in range(-age):
            old = backward(row, width)
            assert evolve(old, 1) == row
            row = old
    detector = reader()
    reports = []
    for j in range(-6, m+17):
        offset = route(program, t+j)-(t+j)-origin
        if detector.read(row >> offset & ((1 << sites)-1)):
            reports.append(j)
        row = evolve(row, 1)
    return reports
