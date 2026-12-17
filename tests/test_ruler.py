import unittest

from research.general.ruler.ruler import active, carry, gate, intervene, replay, taps, verify, DEFECT, SEED
from research.general.counted.wire import B


class TestRuler(unittest.TestCase):
    def test_one_defect(self):
        self.assertEqual([i for i in range(-80, 80) if SEED[i] != int(B[i%20])], [14])
        self.assertEqual(DEFECT[14], "0")
        verify()

    def test_addresses(self):
        self.assertEqual(taps(0), [])
        self.assertEqual(taps(9), [0, 1, 3, 5, 7, 9, 11, 14, 17])
        self.assertEqual([active(i) for i in range(1, 9)], [0, 1, 0, 2, 0, 1, 0, 3])

    def test_clock(self):
        rows = list(replay(16))
        self.assertEqual(rows, list(replay(16, "python")))
        self.assertEqual(len(rows), 31)
        self.assertEqual(rows[0], (1, 0, 0, 385, 384, 0, 1, 1))
        for k, i, d, tick, site, value, left, out in rows:
            self.assertEqual(gate(k, d), (tick, site))
            self.assertEqual(value, 1-((k >> i) & 1))
            self.assertEqual(out, left ^ value)

    def test_intervention(self):
        for i in range(4):
            for _, _, x, y in intervene(i, 5):
                self.assertNotEqual(x, y)

    def test_carry(self):
        for i in range(4):
            rows = list(carry(i, 5))
            for k, (_, x, target, y, other) in enumerate(rows):
                self.assertNotEqual(x[-1], y[-1])
                self.assertEqual(target ^ other, k%2)
