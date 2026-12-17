import unittest

from research.canal.spare.canal_spare import approach, install, replay


class SpareTests(unittest.TestCase):
    def test_departure(self):
        for f in (2, 4, 13):
            a, b = install(f, 0), install(f, 1)
            self.assertEqual(a.data[:-2], b.data[:-2])
            self.assertEqual([a.data[-2:], b.data[-2:]], ["00", "10"])
            self.assertEqual(len(b.data), 41*(f+1)+31+f)

    def test_launch_veto_and_spare(self):
        for f in (2, 6):
            due = f+72+129*(f+1)
            self.assertEqual(replay(f, 1)[1], due)
            self.assertIsNone(replay(f, 0)[1])
            self.assertIsNone(replay(f, 1, at=0, pair="00")[1])
            for t in range(1, f):
                self.assertEqual(replay(f, 1, at=t, pair="01")[1], due)

    def test_truth_table(self):
        for backend in ("auto", "python"):
            for b in range(2):
                for pair in ("00", "01", "10", "11"):
                    _, tick = replay(3, b, at=2, pair=pair, suffix="11100101", backend=backend)
                    self.assertEqual(tick, 591 if "1" in pair else None)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            approach(1)
        with self.assertRaises(ValueError):
            replay(3, 1, at=3, pair="10")
        with self.assertRaises(ValueError):
            replay(3, 1, at=1, pair="0")
