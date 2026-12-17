from unittest import TestCase, skipUnless

from research.moving_reel.drain.moving_reel_drain import BASE, EDIT, TAPS, install, replay
from research.general.orbits.orbits import EXE


class Drain(TestCase):
    def test_literal(self):
        a, b = install(0), install(1)
        self.assertEqual(a.start, 9)
        self.assertEqual(a.left, b.left)
        self.assertEqual(len(a.data), 1554)
        self.assertEqual([i for i in range(9, 1563) if a[i] != b[i]], [1556])
        for v, row in enumerate((a, b)):
            self.assertEqual([row[BASE+i] for i in TAPS[:3]], [0, 1, v])

    @skipUnless(EXE.is_file(), "build native replay")
    def test_four(self):
        self.assertEqual(replay(0)[1], 3175)
        self.assertIsNone(replay(1)[1])
        for e in EDIT:
            self.assertIsNone(replay(0, e)[1])

    def test_validation(self):
        with self.assertRaises(ValueError):
            install(2)
        with self.assertRaises(ValueError):
            replay(1, EDIT[0])
