import unittest

from research.double_relay_bobbin_track.quiet_anchor_axis.double_relay_bobbin_track_quiet_anchor_axis import (
    branch, choose, physical, reduced, room, words
)


class AnchorAxisTest(unittest.TestCase):
    def test_every_field(self):
        for n in range(4):
            m = n+1
            for w in words(n):
                for j in range(m):
                    a = branch(w, j, 0)
                    b = branch(w, j, 1)
                    self.assertEqual((a.generated, b.generated), ("", "101101"))
                    self.assertEqual((a.appendant, b.appendant), (0, 32))
                    self.assertEqual((a.k, b.k), (112*m+56, 112*m+56))
                    self.assertEqual(b.initial-a.initial, (2*(256**3-256)) << (56*j))

    def test_rate(self):
        for r in range(1024):
            m = room(r)+1
            self.assertGreaterEqual(1 << m, (8*m) << r)

    def test_general_clock(self):
        for p in (1, 2, 4, 8):
            for code in range(1 << p):
                def f(i, x):
                    # Arbitrary anti-periodic orbit along the first-coordinate shift.
                    v = i+int(x[0])+3*int(x[1:], 2)
                    return ((code >> (v % p)) ^ (v//p)) & 1
                i, j, pairs = choose(4, p, f)
                self.assertLessEqual(i, 2*p)
                self.assertLess(j, 4)
                self.assertEqual(len(pairs), len(set(pairs)))
                self.assertGreaterEqual(32*len(pairs), 16)
                for w in pairs:
                    for b in (0, 1):
                        self.assertEqual(f(i, w[:j]+str(b)+w[j:]), b)

    def test_common_aperture(self):
        records = list(physical())
        self.assertEqual({w for _, _, w, b, q in records}, {"0111", "1000", "1011"})
        self.assertEqual(len(records), 6)
        for _, _, _, b, q in records:
            self.assertEqual(q.report, (33, 5239, 1-b))
            self.assertEqual(q.capture, (65, 5271, b))
            self.assertEqual((q.first, q.forced), (None, 13257) if b else (13257, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            branch("01", 3, 1)
        with self.assertRaises(ValueError):
            room(-1)
        with self.assertRaises(ValueError):
            list(reduced(6, 5))
        with self.assertRaises(ValueError):
            choose(2, 16, lambda i, x: 0)


if __name__ == "__main__":
    unittest.main()
