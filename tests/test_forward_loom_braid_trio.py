from itertools import product
import unittest

from research.forward_loom_braid.trio.forward_loom_braid_trio import COMMAND, PORT, board, replay


class TestBraidTrio(unittest.TestCase):
    def test_independent_data(self):
        x = board("000", [(202, 0, 1), (232, 1, 0)])
        y = board("111", [(202, 0, 1), (232, 1, 0)])
        self.assertEqual(x.start, -88)
        self.assertEqual(len(x.data), 99)
        self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v],
                         [0, 6, 10])

    def test_table(self):
        self.assertEqual(len(COMMAND), 88)
        for m, i in product(COMMAND, range(8)):
            p, s = i & 1, (i >> 1) & 1
            with self.subTest(m=m, i=i):
                trace = replay(f"{i:03b}", [(m, p, s)], east="110101", right="1101", backend="python")
                self.assertEqual(trace.final, (m >> i & 1, p, s))

    def test_persistent_flip(self):
        n = 120
        modes = [(1, 0, 0)]*n
        x = replay("000", modes, right="1")
        for port in ("a", "b", "c", "answer"):
            y = replay("000", modes, flip=(0, port), right="1")
            self.assertTrue(all(a.saved != b.saved for a, b in zip(x.rounds, y.rounds)))

    def test_independent_reread(self):
        modes = [(1, 0, 0), (202, 1, 1)]
        baseline = replay("000", modes)
        moved = replay("000", modes, flip=(0, "side"))
        self.assertEqual(baseline.rounds[1].inputs, (1, 0, 0))
        self.assertEqual(moved.rounds[1].inputs, (1, 1, 0))
        self.assertEqual((baseline.final, moved.final), ((0, 1, 1), (1, 1, 1)))

    def test_arrival(self):
        modes = [(1, 0, 0)]*6
        x = replay("000", modes, finish=(1, 1, "001"))
        self.assertEqual((x.arrival, x.earlier_gap, x.gap, x.writes), (177, 21, 391, 0))
        for port in PORT:
            y = replay("000", modes, finish=(1, 1, "001"), flip=(int(port == "side"), port))
            self.assertEqual((y.arrival, y.gap, y.writes), (177, None, 2))

    def test_short(self):
        self.assertEqual(replay("000", [(1, 0, 0)], backend="python").final, (1, 0, 0))
        self.assertEqual(replay("101", []).final, (1, 0, 1))


if __name__ == "__main__":
    unittest.main()
