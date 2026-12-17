from unittest import TestCase

from research.compass.tally.compass_tally import evolve
from research.copper.pad.copper_pad import penultimate, replay, source


class TestCopperPad(TestCase):
    def test_source(self):
        for n in (0, 1, 2, 10, 50, 100):
            (x, t), (y, u) = source(n, 0), source(n, 1)
            self.assertEqual(t, u)
            self.assertEqual(t, (1 << (109+2*n)) + 1)
            self.assertEqual(x, "10" + "0"*(104+2*n))
            self.assertEqual(y, "11" + "0"*(104+2*n))

    def test_one_pin(self):
        x, y = penultimate(0), penultimate(1)
        self.assertEqual([i-73 for i, (a, b) in enumerate(zip(x, y)) if a != b], [30])
        for k in (30, 31):
            self.assertEqual(evolve(k, 4), k ^ 1)

    def test_cone(self):
        for backend in ("python", "auto"):
            self.assertEqual(replay(0, backend)[1:], (0xe2291ef88, None))
            self.assertEqual(replay(1, backend)[1:], (0xef937875b, 72))
            self.assertEqual(replay(1, backend, veto=True)[1:], (0xef937875b, None))

    def test_invalid(self):
        for n, b in ((-1, 0), (0, 2)):
            with self.assertRaises(ValueError):
                source(n, b)
        with self.assertRaises(ValueError):
            replay(0, veto=True)
