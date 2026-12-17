"""Two chronological moving samples per Queue symbol despite erasures.

The first scan obtains a length, then the execution pass reads the evolving
heads from the same orbit. The table comes from the original short header.
The observer supplies the moving addresses and dates. No stationary alarm
or autonomous control circuit is claimed.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer
from research.compass.tally.compass_tally import calibration


CHANNELS = ("head", "early", "late")


@dataclass(frozen=True)
class Sample:
    channel: str
    tick: int
    site: int
    value: int


@dataclass(frozen=True)
class Window:
    scan: bool
    index: int
    nominal: int
    lag: int
    start: int
    end: int
    pair: tuple[Sample, Sample]
    answer: str | None


def default(scan, index):
    """Omitting the early tap makes decoding independent of calibration."""
    return "early", 0


def decode(bits, reference=None):
    """The omitted channel is absent from the dictionary."""
    if len(bits) != 2 or not bits.keys() <= set(CHANNELS):
        raise ValueError("need two distinct channels")
    if "early" in bits and reference not in (0, 1):
        raise ValueError("missing calibration")
    if "head" in bits:
        high = not bits["head"]
    else:
        high = not (bits["early"] ^ bits["late"] ^ reference)
    if high:
        return "1"
    empty = bits["late"] if "late" in bits else bits["early"] == reference
    return None if empty else "0"


def sample_pair(observer, q, scan, n, t, lag, lost):
    """Read retained cells only, with one fixed missing channel per window."""
    if lost not in CHANNELS or lag < 0:
        raise ValueError("invalid channel or delay")
    j = 3*n
    unit = q.P << j
    start = t+unit*(1+8*lag)
    end = start+2*unit
    samples = []
    for channel in CHANNELS:
        if channel == lost:
            continue
        tick = end if channel == "late" else start
        ray = j+1 if channel == "head" else j+2
        value = int(observer.ray(q, tick, ray))
        samples.append(Sample(channel, tick, tick-q.distance(ray), value))
    ref = (None if lost == "early" else
           calibration(q.header, q.distance(j+2), (q.P << (j+1))+1))
    answer = decode({s.channel: s.value for s in samples}, ref)
    return Window(scan, n, t, lag, start, end, tuple(samples), answer)


def windows(observer: Observer, plan=default):
    """Yield a finite scan then an unbounded stream of execution windows.

    plan(scan, index) returns the omitted channel and number of whole
    opportunities missed before the next successful pair. A fresh observer
    must be mounted at tick zero. Plan choices do not change the row.
    """
    if observer.tick:
        raise ValueError("need a fresh observer")
    q = observer.board()
    slot = observer.length//observer.size
    n = t = lag = 0
    while True:
        lost, misses = plan(True, n)
        if misses < 0:
            raise ValueError("negative missed count")
        lag += misses
        visit = sample_pair(observer, q, True, n, t, lag, lost)
        yield visit
        if visit.answer is None:
            break
        t += (q.P << (3*n))*(1 if visit.answer == "1" else 3)
        n += 1
    edge = 3*n
    resume = visit.end//(8*q.P)+1
    n = t = 0
    while True:
        lost, misses = plan(False, n)
        if misses < 0:
            raise ValueError("negative missed count")
        lag = (resume if n == 0 else (lag+7)//8)+misses
        visit = sample_pair(observer, q, False, n, t, lag, lost)
        yield visit
        unit = q.P << (3*n)
        if visit.answer is None:
            t += 7*unit
            edge += 3
        elif visit.answer == "0":
            t += 3*unit
        else:
            offset = slot*(n % observer.size)
            payload = 2*int(q.data[offset:offset+slot][::-1], 2)
            t += unit+q.P*(payload << edge)
            edge += payload.bit_length()
        n += 1
