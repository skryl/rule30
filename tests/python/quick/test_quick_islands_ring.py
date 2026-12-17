import unittest

from research.quick.islands_ring.quick_islands_ring import TAIL, controls, cutoff, encode, ready, replay, validate, width
from research.general.rule30.rule30 import words


class IslandsRing(unittest.TestCase):
    def test_tables(self):
        validate()

    def test_small_tapes(self):
        for w in words(4):
            replay(w, rounds=2)
        for w in ("", "0", "000", "1"):
            self.assertEqual(replay(w).reports, ())
        self.assertEqual(replay("100").reports, (2477,))

    def test_direct_generated_and_periodic(self):
        result = replay("100001")
        self.assertEqual(result.marks[:6], (5, 17, 23, 29, 35, 41))
        self.assertEqual(result.reports[:6], (1517, 7517, 7946, 7953, 7963, 7970))
        self.assertEqual(replay("111111").reports, (1517,))
        self.assertEqual(replay("1111111").reports, (1517,))

    def test_two_real_shifts(self):
        self.assertEqual(replay("110000"*4).reports, ())
        result = replay("110000"*3+"100000", suppress=True)
        self.assertTrue(result.suppressed)
        self.assertEqual(result.marks[:3], (89, 95, 101))
        self.assertEqual(result.reports[0], cutoff(24)+26)

    def test_late(self):
        for k in (0, 19):
            for a in (0, 1):
                for b in (0, 1):
                    z = replay("110000", late=(k, a, b))
                    self.assertEqual(z.reports, ())
                    if a == b:
                        self.assertEqual(z.late, ())
                    else:
                        first = cutoff(6)+43+17*k
                        self.assertEqual(z.late[:3], (first, first+7, first+17))

    def test_single_bit_routing(self):
        for n in (3, 6, 7):
            a = controls("0"*n)
            for i in range(n):
                b = controls("0"*i+"1"+"0"*(n-i-1))
                changes = [j for j, (x, y) in enumerate(zip(a, b)) if x != y]
                expected = [n+2+i]
                if i % 6 == 5:
                    expected.insert(0, i+1)
                if n % 3 == 0:
                    first = ready(n)//240+3*i
                    expected.extend(([first] if i % 6 == 1 else [])+[first+1]+
                                    ([first+2] if i % 6 == 0 else []))
                self.assertEqual(changes, expected)

    def test_full_patch(self):
        row = encode("10")
        self.assertEqual((row.left, row.right), (TAIL, "0"))
        self.assertEqual(len(row.data), width(2)+10)
        short = encode("10", cone=5000)
        self.assertTrue(row.data.endswith(short.data))
        self.assertEqual(replay("001", full=True).reports[0], 3917)

    def test_guard(self):
        with self.assertRaises(ValueError):
            replay("110000", suppress=True)
        with self.assertRaises(ValueError):
            replay("001", late=(1, 1, 1))
        with self.assertRaises(ValueError):
            replay("", rounds=-1)
        with self.assertRaises(ValueError):
            replay("", late=(-1, 1, 0))


if __name__ == "__main__":
    unittest.main()
