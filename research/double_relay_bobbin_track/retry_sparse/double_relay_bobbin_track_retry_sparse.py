"""An online reader at a permanent laboratory column of the Queue encoding.

The program fixes both measured dates per command. The observer accepts
a raw pair, compares it with a clock derived from the elapsed register,
and updates its registers. The observed patch and its length are never
arguments to the arithmetic update. The clock calibration and unbounded
natural-number registers are external to Rule 30.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board, calibration
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Record:
    index: int
    ticks: tuple[int, int]
    bits: str
    clock: str
    phase: int
    answer: str | None
    width: int | None
    nominal: int | None
    prior: str | None = None


class Reader:
    """Each push consumes exactly the next two bits from the same column."""

    def __init__(self, p, site=0):
        if site < 0:
            raise ValueError("site must be nonnegative")
        self.site = site
        self.q = Board(0, header(p))
        self.size = len(p.rules)
        self.slot = len(self.q.data)//self.size
        self.width = None
        self.base = self.edge = self.extension = self.n = 0

    def dates(self, n):
        return tuple(self.site+self.q.distance(3*n+i) for i in (1, 2))

    def _compare(self, ticks, bits):
        d = 1 << (3*self.n)
        phase = 9*d-(self.base//self.q.P) % (8*d)
        clock = "".join(str(calibration(self.q.header, t-self.site,
                                       self.q.P*phase+1+t)) for t in ticks)
        answer = "1" if bits[0] != clock[0] else "0" if bits[1] != clock[1] else None
        return answer, clock, phase

    def push(self, bits):
        if len(bits) != 2 or any(b not in "01" for b in bits):
            raise ValueError("expected exactly two bits")
        ticks = self.dates(self.n)
        answer, clock, phase = self._compare(ticks, bits)
        prior = None
        if self.width is None and answer is None:
            # End of the original input. The same raw pair is now interpreted
            # with the accrued appendants included in the clock phase.
            prior = clock
            self.width = self.n
            self.base += self.q.P*(self.extension << (3*self.n))
            self.edge += 3*self.n
            self.extension = 0
            answer, clock, phase = self._compare(ticks, bits)
        entry = Record(self.n, ticks, bits, clock, phase, answer,
                       self.width, self.base if self.width is not None else None, prior)
        self.base += (self.q.P << (3*self.n))*{"1": 1, "0": 3, None: 7}[answer]
        if answer == "1":
            start = self.slot*(self.n % self.size)
            payload = 2*int(self.q.data[start:start+self.slot][::-1], 2)
            if self.width is None:
                self.extension += payload << self.edge
            else:
                self.base += self.q.P*(payload << self.edge)
            self.edge += payload.bit_length()
        elif answer is None:
            self.edge += 3
        self.n += 1
        return entry


def cursor(p, g, width, n, column):
    """Known initial width. Read only the first n pairs from column(t)."""
    if min(width, n) < 0:
        raise ValueError("negative initial width or command count")
    r = Reader(p, g)
    r.width, r.edge = width, 3*width
    for i in range(n):
        r.push("".join(str(int(column(t))) for t in r.dates(i)))
    return r.base, r.edge


def nominal(p, g, width, n, column):
    """Nominal opening tick obtained from the fixed site g."""
    return cursor(p, g, width, n, column)[0]


def replay(p, x, count, *, site=0, flip=None, full=False, backend="auto"):
    """Obtain raw samples at fixed dates, then feed the observer in order."""
    if count < 0:
        raise ValueError("negative command count")
    r = Reader(p, site)
    probes = [(t, site, 1) for n in range(count) for t in r.dates(n)]
    if not probes:
        return []
    if flip is not None and (flip[0] < 0 or flip[1] >= site):
        raise ValueError("expected a nonnegative date and an upstream edit")
    raw = sample(x, probes, backend, flip=flip)[1] if full else moving(x, probes, flip)
    return [r.push(a+b) for a, b in zip(raw[::2], raw[1::2])]


def emission(p, visit, *, late):
    """An actual decision cell on the moving orbit after the opening."""
    if visit.width is None or visit.width >= visit.index:
        raise ValueError("choose a command beyond the original word")
    q = Board(0, header(p))
    tick = visit.nominal+(q.P << (3*visit.index))*(3 if late else 1)
    if visit.ticks[int(late)] <= tick:
        raise ValueError("this column intercepts the ray before or at emission")
    return tick, tick-q.distance(3*visit.index+(2 if late else 1))


def far(p, width, horizon):
    """A sufficient common post-write site, usually far from minimal."""
    if min(width, horizon) < 0:
        raise ValueError("negative bound")
    cap = width+horizon*max(map(len, p.rules))
    return Board(0, header(p)).P*((1 << (3*(horizon+cap)))+1+(3 << (3*horizon)))


if __name__ == "__main__":
    p = Program(("0",))
    x = encode(p, "1")
    for site in (0, 16000):
        visits = replay(p, x, 3, site=site)
        for v in visits:
            print(site, v.ticks, v.bits, v.clock, v.answer or "empty")
    flip = emission(p, visits[-1], late=True)
    print("edit", flip, replay(p, x, 3, site=site, flip=flip)[-1].answer)
