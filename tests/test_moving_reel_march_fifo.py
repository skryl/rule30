import unittest
from itertools import product

from research.moving_reel.march_fifo.moving_reel_march_fifo import install, replay


class MarchFifoTest(unittest.TestCase):
    def test_all_gates(self):
        for f, a, b in product(range(16), (0, 1), (0, 1)):
            result = replay(f"{f:x}", a, b, east="101100010"*4)
            self.assertEqual(result.history, (f"{a}{b}", f"{b}{f >> (2*a+b) & 1}"))

    def test_exterior(self):
        for turns in (None, 20):
            x, y = (install("66", a, a, turns=turns, full=turns is None) for a in (0, 1))
            self.assertEqual([i for i in range(x.start, 24) if x[i] != y[i]], [11, 12])

    def test_finite(self):
        self.assertEqual(replay("", 1, 0, full=True).history, ("10",))
        answer = replay("678e", 1, 0, full=True)
        self.assertEqual(answer.history, ("10", "01", "11", "11", "11"))
        self.assertEqual(answer.last_tick, 572)

    def test_loop(self):
        self.assertEqual(replay("6", 0, 1, turns=96).history, ("01", "11", "10")*32+("01",))
        self.assertEqual(replay("6", 1, 1, "python", turns=3).history, ("11", "10", "01", "11"))

    def test_generated_operands(self):
        for f, a in (("8", 1), ("e", 0)):
            old, new = f"{a}{a}", f"{1-a}{1-a}"
            self.assertEqual(replay(f, a, a, turns=8).history, (old,)*9)
            self.assertEqual(replay(f, a, a, turns=8, edit=(4, 0)).history,
                             (old,)*5+(f"{a}{1-a}",)+(new,)*3)
            self.assertEqual(replay(f, a, a, turns=8, edit=(4, 1)).history,
                             (old,)*5+(new,)*4)
