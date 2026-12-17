import unittest

from research.forward_loom.b75_diagonal_station.forward_loom_b75_diagonal_station import replay, upper


class StationTest(unittest.TestCase):
    def test_same_guard(self):
        for b in (0, 1):
            self.assertEqual(len({upper(s, b)[28:] for s in range(3)}), 1)
        for s in range(3):
            a, b = upper(s, 0), upper(s, 1)
            self.assertEqual(len(a), 13243)
            self.assertEqual([j for j in range(len(a)) if a[j] != b[j]], [34])

    def test_raw(self):
        for s, row in enumerate(((12, 10), (13, 6), (14, 8))):
            for b in (0, 1):
                for east in ("", "101101101", "1111000011110000"):
                    _, port, label, pair = replay(s, b, east)
                    self.assertEqual((port, label, pair), (str(b), row[b], str(b)+"1"))


if __name__ == "__main__":
    unittest.main()
