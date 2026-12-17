import unittest

from research.flare.pin.flare_pin import place
from research.general.orbits.orbits import sample
from research.penta.equal_retry.penta_equal_retry import DATE, PERIOD, cases, search, variants


class Retry(unittest.TestCase):
    def test_edge_and_opposite_phase(self):
        for _, x, _, contact in cases():
            if contact is None:
                continue
            u, i = contact
            windows = [(u+k*1024, i+k*1024, 20) for k in range(-2, 9)]
            _, words = sample(x, windows)
            self.assertEqual("".join(z[0] for z in words), "10101010101")
            self.assertEqual(len({z[1:] for z in words}), 1)

    def test_wake_uses_only_western_sites(self):
        counts = {"01": 1265, "10": 1240, "11": 1300}
        for raw, x, _, contact in cases():
            if not contact:
                continue
            u, i = contact
            t, a = u+PERIOD, i+PERIOD
            paths = {(w, b): e for w, b, e in variants(x, contact)}
            self.assertEqual(paths[True, True], [])
            self.assertEqual(paths[True, False], [(t, a)])
            west = paths[False, True]
            self.assertEqual(len(west), counts[raw])
            self.assertTrue(all(tick == t and i-PERIOD <= j < a for tick, j in west))
            self.assertEqual(paths[False, False], west+[(t, a)])
            # Erasing both at the late tick reproduces the whole future
            # of the hypothetical earlier flip inside this sampled window.
            window = [(t+100, i-PERIOD-100, 2*PERIOD+201)]
            _, mixed = sample(x, window, flips=paths[False, False])
            _, absent = sample(x, window, flip=contact)
            self.assertEqual(mixed, absent)

    def test_thirteen_outcomes(self):
        self.assertEqual(place(DATE)+2, 5309139)
        self.assertEqual(DATE+2*place(DATE)-3, 10784175)
        self.assertEqual(search(DATE), [DATE])


if __name__ == "__main__":
    unittest.main()
