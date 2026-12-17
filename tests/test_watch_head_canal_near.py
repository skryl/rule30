"""A shared vertical oscillator across the Cable and Watch installations."""

import unittest

from research.general.orbits.orbits import EXE
from research.watch_head_canal.near.watch_head_canal_near import cable, deadline, near_pin, replay, saved
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import pin, release


class NearTests(unittest.TestCase):
    def test_exact_savings(self):
        for t in range(8193):
            self.assertEqual(near_pin(t)+saved(t), pin(t))
            self.assertEqual(deadline(t)+2*saved(t), release(t))
            self.assertLessEqual(3*deadline(t), 55*t+942)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_confirm_and_cancel(self):
        r = replay(0x583d)
        self.assertEqual((r.pin, r.triple, r.lost, r.echo), (1199, 2513, 2514, 2515))
        self.assertEqual((r.recovered_release, r.compared_ticks), (120, 2515))
        self.assertEqual(replay(0x583c).lost, None)
        for t in (4, 77, 120):
            self.assertIsNone(replay(0x583d, flip=t).lost)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_three_phases(self):
        for t in (120, 124, 128):
            r = replay(0x583c, T=t, flip=39)
            self.assertEqual((r.received, r.lost, r.recovered_release), (1, deadline(t), t))

    def test_contact(self):
        with self.assertRaises(ValueError):
            cable(0x583c, T=116)
        with self.assertRaises(ValueError):
            replay(0x583d, flip=121)


if __name__ == "__main__":
    unittest.main()
