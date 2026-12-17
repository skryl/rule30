"""Check the phase gap, the common suffix, and the mark counterexample."""
from unittest import TestCase

from research.compass.ring.compass_ring import BASE, PILOT, Observer, bank, clipped, launch
from research.general.orbits.orbits import cone, sample


class TestRingWindow(TestCase):
    def test_exact_gap(self):
        for d in [*range(16), 64, 256]:
            prefix = "000"*d
            delta = launch(0, prefix+"001") - launch(0, prefix+"000")
            self.assertEqual(32*delta, 26 << (12*d+9))

    def test_returns(self):
        for k in range(10):
            d = 9+k
            self.assertEqual(clipped(BASE, 26 << d, d).data, cone(BASE, -d, 150))

    def test_identical_upper_cells(self):
        def trace(w):
            seed = clipped(BASE, 32*launch(0, w)+1, 64)
            reader = Observer(seed, bank(PILOT), width=64)
            events = [reader.observe().head for _ in range(4)]
            _, windows = sample(seed, [(32, 151, 1), (4704, 4823, 1)])
            self.assertEqual(windows, ["1", "1"])
            self.assertEqual(events[2].lines[-1], int(w[-1]))
            self.assertEqual(events[2].tick, 4704 if w[-1] == "1" else 1632)
            return cone(seed, -9, 150), seed.right

        self.assertEqual(trace("000"), trace("001"))
