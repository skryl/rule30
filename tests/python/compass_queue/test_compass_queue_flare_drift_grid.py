import unittest

from research.compass_queue.flare_drift_grid.compass_queue_flare_drift_grid import date, install, replay
from research.general.orbits.orbits import EXE


class GridTest(unittest.TestCase):
    def test_small(self):
        self.assertEqual(replay("10", "python").first, date(3))
        for word in ("", "1", "00", "11", "1010"):
            with self.assertRaises(ValueError):
                replay(word)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_marked(self):
        for m in range(4):
            live = "01"*(m+1)
            self.assertIsNone(replay(live).first)
            x = install(live)
            for i in range(m+1):
                word = "01"*i+"10"+"01"*(m-i)
                y = install(word)
                self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
                n = 5*m+3+2*i
                self.assertEqual([x.start+j for j, (a, b) in enumerate(zip(x.data, y.data))
                                  if a != b], [597+429*n])
                g = replay(word)
                self.assertEqual((g.empty, g.first, g.generated),
                                 (n, date(n), "01"*i+"0"+"01"*(m-i)))


if __name__ == "__main__":
    unittest.main()
