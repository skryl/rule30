import unittest

from research.forward_loom.b75_pulse.forward_loom_b75_pulse import VALID, board, replay, warning


class Pulse(unittest.TestCase):
    def test_ready(self):
        self.assertEqual(board().left, "0111111")
        with self.assertRaises(ValueError):
            board(1)

    def test_exact_terminal(self):
        run = replay()
        self.assertEqual(run.packets, (0, 80, 160))
        self.assertEqual(run.pops, (7, 87, 167))
        self.assertEqual(run.reports, (7,))
        for payload in ("1", "00100", "1011", "01"*128):
            self.assertEqual(tuple(8*j for j in warning(payload)), run.packets)

    def test_cancellation(self):
        r = replay(cancel=20)
        self.assertEqual(r.pops[:2], (7, 87))
        self.assertNotIn(167, r.pops)
        self.assertNotIn(7, r.reports)

    def test_natural_data(self):
        for i, start in enumerate(VALID):
            replay(start | (i << 5), rounds=10, right="101")


if __name__ == "__main__":
    unittest.main()
