from itertools import product
import unittest

from research.forward_loom_braid.relay.forward_loom_braid_relay import READ, board, replay


class TestBraidRelay(unittest.TestCase):
    def test_independent_data(self):
        x = board(0, "010", ["or", "keep"])
        y = board(1, "110", ["or", "keep"])
        self.assertEqual(x.start, -90)
        self.assertEqual(len(x.data), 105)
        self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v],
                         [0, 13])

    def test_table(self):
        for m, a, b, s in product(READ, range(2), range(2), range(2)):
            with self.subTest(m=m, a=a, b=b, s=s):
                trace = replay(a, str(b)+str(s), [m], east="110101", right="1101")
                expected = {"nor": not (a or b), "or": a or b, "keep": a and not b,
                            "imply": not a or b}[m]
                self.assertEqual((trace.memory, trace.pin), (expected, s))

    def test_persistent_flip(self):
        n = 120
        x = replay(0, "0"*(n+1), ["nor"]*n, right="1")
        for port in ("old", "pin", "live"):
            y = replay(0, "0"*(n+1), ["nor"]*n, flip=(0, port), right="1")
            self.assertTrue(all(a.saved != b.saved for a, b in zip(x.rounds, y.rounds)))

    def test_arrival(self):
        modes = ["nor", "or", "keep", "imply", "nor", "nor"]
        x = replay(0, "0011010", modes, finish=("nor", "001"))
        y = replay(0, "0011010", modes, finish=("nor", "001"), flip=(5, "live"))
        self.assertEqual((x.arrival, x.earlier_gap, x.gap, x.writes), (191, 3, 405, 0))
        self.assertEqual((y.arrival, y.gap, y.writes), (191, None, 2))

    def test_short(self):
        self.assertEqual(replay(0, "00", ["nor"], backend="python").memory, 1)
        self.assertEqual(replay(1, "0", []).memory, 1)


if __name__ == "__main__":
    unittest.main()
