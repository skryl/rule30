import unittest

from research.compass_queue.flare_drift_grid_both.compass_queue_flare_drift_grid_both import date, install, replay
from research.general.orbits.orbits import EXE


def changes(x, y):
    return [x.start+k for k, (a, b) in enumerate(zip(x.data, y.data, strict=True)) if a != b]


class GridBothTest(unittest.TestCase):
    def test_domain(self):
        for word in ("", "1", "00", "1010", "1111", "1110", "0001", "1000", "1x"):
            with self.assertRaises(ValueError):
                replay(word)

    def test_independent(self):
        for m in range(6):
            x = install("01"*(m+1))
            self.assertEqual(len(x.data), 429*(7*m+7)+2)
            for i in range(m+1):
                y, z = (install("01"*i+mark+"01"*(m-i)) for mark in ("11", "10"))
                for r in (y, z):
                    self.assertEqual((r.start, r.left, r.right), (597, x.left, x.right))
                self.assertEqual(changes(x, y), [597+429*(5*m+6+2*i)])
                self.assertEqual(changes(y, z), [597+429*(5*m+3+2*i)])

    def test_minimum(self):
        r = replay("10", "python")
        self.assertEqual(r.commands, ((1194, 0, "10"), (2052, 1, "00"),
                                      (2910, 0, "0"), (3768, 1, "")))
        self.assertEqual(r.first, 3768)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_family(self):
        for m in range(4):
            live = replay("01"*(m+1))
            self.assertIsNone(live.first)
            self.assertIsNone(live.empty)
            self.assertEqual([t for t, _, _ in live.commands],
                             [date(j)-j % 2 for j in range(7*m+7)])
            seen = set()
            for i in range(m+1):
                for mark, generated, offset in (("10", "0", 3), ("11", "001", 6)):
                    n = 5*m+offset+2*i
                    result = replay("01"*i+mark+"01"*(m-i))
                    self.assertEqual((result.empty, result.first), (n, date(n)))
                    self.assertEqual(result.generated, "01"*i+generated+"01"*(m-i))
                    self.assertEqual(result.commands[2*m+2+2*i][2], generated+"01"*m)
                    self.assertEqual([t for t, _, _ in result.commands],
                                     [date(j) for j in range(n+1)])
                    seen.add(result.first)
            self.assertEqual(len(seen), 2*m+2)


if __name__ == "__main__":
    unittest.main()
