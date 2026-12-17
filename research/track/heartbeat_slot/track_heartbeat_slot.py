"""Find a joint pulse-free interval and check the forced two-pin failure."""
from bisect import bisect_left

from research.general.orbits.orbits import sample
from research.track.heartbeat.track_heartbeat import horizon
from research.track.origin.track_origin import dates, initial
from research.track.signal.track_signal import encode
from research.track.clock_repeat.track_clock_repeat import latch


def slot(left, right, a, b, edge, p, q, radius, start):
    """First safe interval within two supplied clock prefixes, if any."""
    if min(radius, start) < 0:
        raise ValueError("nonnegative radius and start required")
    for trace in (left, right):
        if not trace or trace[0] < 0 or any(u > v for u, v in zip(trace, trace[1:])):
            raise ValueError("two nonempty sorted prefixes of natural dates required")
    while True:
        end = horizon(a, b, edge, p, q, start)
        if end+radius >= min(left[-1], right[-1]):
            return None
        upcoming = min(seq[bisect_left(seq, start-radius)] for seq in (left, right))
        if upcoming > end+radius:
            return start, end
        start = upcoming+radius+1


def replay(row, a, b, p, q, interval, backend="auto"):
    """Use for small intervals only. Return both ticks at the offending pin."""
    start, end = interval
    mode, samples = sample(row, [(t, a, b+1-a) for t in range(start, end+1)], backend)
    for i, strip in enumerate(samples):
        for col, period in ((a, p), (b, q)):
            if i >= period and strip[col-a] != samples[i-period][col-a]:
                return mode, col, start+i-period, start+i
    raise AssertionError("no disagreement inside interval")


if __name__ == "__main__":
    f = list(dates("010", "00000", 128))
    g = list(dates("010", "10000", 128))
    window = slot(f, g, -1, 2, 0, 2, 3, 10, 25)
    x = initial(latch("010"), encode("00000"))
    print("early interval", window, "mismatch", *replay(x, -1, 2, 2, 3, window))
    after = slot(f, g, -1, 2, 0, 2, 3, 10, max(f[24], g[24]))
    if after:
        print("later interval, endpoint bit lengths only", tuple(t.bit_length() for t in after))
