import unittest

from research.copper_guard.chime.copper_guard_chime import flag, install, replay, stock
from research.general.orbits.orbits import sample


class Chime(unittest.TestCase):
    def test_unshifted(self):
        for header in ("", "00", "101001"):
            seed = stock(header)
            placed = install(0, 0, header)
            self.assertTrue(all(seed[i] == placed[i] for i in range(-500, 50)))

    def test_shifted(self):
        for header in ("", "001000000000"):
            for a, r in ((0, 32), (16, 48), (32, 32), (64, 32), (128, 0)):
                with self.subTest(a=a, r=r, header=header):
                    observed = replay(a, r, header, 55)[1]
                    reference = replay(a, r, header, 55, "python")[1]
                    self.assertEqual(observed, reference)
                    self.assertEqual(bool(observed), a > r)

    def test_heartbeat(self):
        _, pairs = sample(stock("1001"), [(t, 0, 2) for t in range(660)])
        self.assertEqual(pairs, pairs[:11]*60)

    def test_monitor(self):
        self.assertFalse(flag("0"*24))
        self.assertTrue(flag("1"+"0"*23))
        with self.assertRaises(ValueError):
            flag("000")
