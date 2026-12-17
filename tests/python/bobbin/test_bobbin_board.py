import unittest
from itertools import product

from research.bobbin.board.bobbin_board import Schedule, advance, code, date, residues, schedule, switch, verify


class BobbinBoardTests(unittest.TestCase):
    def test_all_pairs(self):
        for n in range(5):
            words = ["".join(w) for w in product("01", repeat=n)]
            for left, right in product(words, repeat=2):
                w = code(left, right)
                self.assertEqual((len(w), w.count("1")), (90*n+28, 50*n+10))
                self.assertEqual(verify(left, right), 1340*n+389 if left == right else None)

    def test_growth(self):
        self.assertIsNone(verify("01"*15, "10"*15, 15))
        self.assertEqual(verify("10"*15, "10"*15), 1340*30+389)

    def test_schedule(self):
        for n in range(8):
            j = 62*n+17
            for width in (0, 3, 8, 48):
                for k in (0, 1, 2**width, 2**200):
                    s = Schedule(n, j, width, k)
                    t = s.horizon
                    self.assertLess(date(t, ""), s.due)
                    self.assertGreaterEqual(date(t+1, ""), s.due)
                    self.assertLessEqual(s.minimum(t), k)
                    self.assertGreater(s.minimum(t+1), k)
                    self.assertEqual(13*s.rightmost-4*s.due, 104*s.unit+806*n+639)
            self.assertEqual(schedule(n).horizon, 1340*n+389)

    def test_six_and_five(self):
        s = Schedule(0, 18, 31, 2**29)
        v = "1"+"00001"*6
        self.assertTrue(s.early_positive(v))
        self.assertEqual(residues(19, advance(18, v, 1)), (3,)*6)
        self.assertEqual(advance(18, v, 38), "")
        t = Schedule(1, 82, 25, 9*2**25)
        self.assertEqual(switch("1")[1:], switch("0")[1:])
        high, low = (advance(0, switch(b), 82) for b in "10")
        self.assertEqual((len(high), len(low), low[0]), (25, 25, "0"))
        self.assertTrue(t.early_positive(high))
        self.assertEqual(residues(83, advance(82, high, 1)), (3,)*5)
        self.assertEqual(advance(82, high, 35), "")
        self.assertEqual(advance(82, low, 26), "0001000")
        self.assertEqual(advance(82, low, 36), "0001000")

    def test_early_criterion(self):
        for n in range(1, 9):
            for bits in product("01", repeat=n-1):
                w = "1"+"".join(bits)
                for j in range(17, 22):
                    for k in (0, 2**n, 9*2**n, 15*2**n):
                        s = Schedule(0, j, n, k)
                        if date(j+1, advance(j, w, 1)) <= s.trigger:
                            continue
                        x = w
                        for i in range(j, s.horizon):
                            if not x:
                                break
                            x = advance(i, x, 1)
                        self.assertEqual(s.early_positive(w), not x)

    def test_late_exception(self):
        s = Schedule(0, 19, 1, 3000)
        self.assertEqual(advance(19, "1", 18), "")
        self.assertLess(date(37, ""), s.due)
        with self.assertRaises(ValueError):
            s.early_positive("1")

    def test_invalid(self):
        for pair in [("00", "1"), ("q", "1")]:
            with self.assertRaises(ValueError):
                verify(*pair)
        with self.assertRaises(ValueError):
            Schedule(1, 30, 10, 0)
        with self.assertRaises(ValueError):
            schedule(1).early_positive("0")
