from itertools import combinations, product
import unittest

from research.watch_head_canal.tow_chime import watch_head_canal_tow_chime as chime


class TowChimeTests(unittest.TestCase):
    def test_minimum_span(self):
        line = chime.BEAT * 2
        self.assertIsNone(chime.heard(line))
        self.assertEqual(chime.heard("110000111101"), 11)
        for a, b in combinations(range(1, 11), 2):
            self.assertEqual(len({(line[t], line[t+a], line[t+b]) for t in range(137)}), 8)
        for a in range(1, 137):
            self.assertEqual(len({(line[t], line[t+a]) for t in range(137)}), 4)

    @unittest.skipUnless(chime.EXE.is_file(), "make orbit_fast")
    def test_cuts(self):
        for key, v, w in product(chime.KEYS, (0, 1), (0, 1)):
            _, t, window = chime.replay(key, 0, v, w)
            flag = chime.expected(key, v, w)[2]
            self.assertEqual(t, 121082 if flag else None)
            self.assertEqual(window, "11000011110"+str(flag))

    @unittest.skipUnless(chime.EXE.is_file(), "make orbit_fast")
    def test_farther_station(self):
        self.assertEqual(chime.replay("", 1, backend="scalar")[1], 129987)
        self.assertIsNone(chime.replay("1", 1)[1])


if __name__ == "__main__":
    unittest.main()
