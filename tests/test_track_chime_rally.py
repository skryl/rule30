from itertools import product
import unittest

from research.track_chime.rally.track_chime_rally import digits, install, replay, scale, terminal


class RallyTests(unittest.TestCase):
    def test_disjoint(self):
        empty = install("....")
        self.assertEqual(len(digits("....")), 324557)
        for i in range(4):
            for c in "CR":
                r = install("."*i+c+"."*(3-i))
                self.assertEqual((r.left, r.right, r.start, len(r.data)),
                                 (empty.left, empty.right, 15, len(empty.data)))
                diff = [15+k for k, (x, y) in enumerate(zip(empty.data, r.data)) if x != y]
                expected = [101+548*i]
                if c == "R":
                    expected.append(461+548*i)
                self.assertEqual(diff, expected)

    def test_legal(self):
        for n in range(4):
            self.assertGreaterEqual(scale(n), 8*(137*n+145))
            self.assertFalse(terminal("."*n))
            for primary in range(n):
                for rest in product(".R", repeat=n-1):
                    s = "".join(rest)
                    self.assertTrue(terminal(s[:primary]+"C"+s[primary:]))

    def test_unrestricted_station(self):
        for command, tick in [("", None), ("....", None), ("C...", 344),
                              (".C", 2190), ("..CR", 4070), ("...C", 5947),
                              ("R.C.", 344), ("R", 344), ("CC", 344)]:
            self.assertEqual(replay(command)[1], tick)

    def test_limits(self):
        for command in ["R", "..R.", "CC", "RCRC"]:
            with self.assertRaises(ValueError):
                terminal(command)


if __name__ == "__main__":
    unittest.main()
