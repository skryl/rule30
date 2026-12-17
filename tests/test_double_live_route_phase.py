"""Independent readout of the free C track and its bounded phase code."""
from unittest import TestCase

from research.double.live.double_live import seed
from research.double.live_route.double_live_route import address, replay, train_x, train_y
from research.general.orbits.orbits import sample


def paint(transition, initial, y):
    span = len(transition) + 4
    extent = y+2*span+1
    c = list(train_y(y).ljust(9*extent, "0"))
    q = initial
    for n in range(extent):
        offset = n % span
        if offset == 0 and n > span:
            for _ in range(span):
                q = transition[q]
        if offset < 2 or offset == 3+q:
            c[9*n+5] = "1"
    return "".join(c)


def read_phase(transition, samples):
    span = len(transition)+4
    delay = next(i for i in range(1, span+1) if all(samples[i:i+2]))
    q = samples[delay+3:delay+span-1].index(True)
    for _ in range(span-delay):
        q = transition[q]
    return q


class PhaseTest(TestCase):
    def test_noninjective_clock(self):
        # The transient reaches a 3-cycle. The two possible starting
        # labels merge on the first transition.
        transition = (2, 2, 3, 4, 2)
        x, y = 4, 10
        masks = [(True, False, True)]*(x+1)
        span = len(transition)+4
        for initial in (0, 1):
            row = seed(train_x(masks, x), paint(transition, initial, y), 0xFF)
            windows = [(64*(9*n+5)+59, 0, 1) for n in range(y+2*span+1)]
            _, raw = sample(row, windows, "python")
            track = [a == "0" for a in raw]
            q = initial
            for n in range(y+1):
                self.assertEqual(read_phase(transition, track[n:n+2*span+1]), q)
                q = transition[q]
            # Continue well beyond both operands and through the entire
            # auxiliary stream. No extra alarms may appear.
            trace = replay(row, y+2*span+2, "python")
            self.assertEqual(trace.hits, (address(x, 0)[0]+1,))
