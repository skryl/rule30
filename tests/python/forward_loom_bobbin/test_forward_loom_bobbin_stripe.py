import unittest

from research.forward_loom_bobbin.stripe.forward_loom_bobbin_stripe import (
    GROUP, classify, dates, decode, domain, encode, pos, replay,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row, words


class Stripe(unittest.TestCase):
    def test_header_and_bits(self):
        for w in words(7):
            row = encode(w)
            raw, root = decode(row)
            self.assertEqual(raw, w)
            self.assertEqual(root, GROUP*(len(w)//5+2)+1+len(w) % 5)
            self.assertEqual([row[pos(j)] for j in range(len(w))], list(map(int, w)))
            self.assertEqual(row[root+21], 0)
        with self.assertRaises(ValueError):
            encode("a")
        with self.assertRaises(ValueError):
            decode(Row(""))

    def test_only_one_site(self):
        a = encode("0"*16)
        for j in range(16):
            b = encode("0"*j+"1"+"0"*(15-j))
            different = [k+1 for k, (x, y) in enumerate(zip(a.data, b.data)) if x != y]
            self.assertEqual(different, [pos(j)])
            self.assertEqual((a.left, a.right), (b.left, b.right))

    def test_source(self):
        for w in words(10):
            if domain(w):
                self.assertEqual(classify(w), "1" not in w or w.index("1") % 5 == 3)
        self.assertEqual(list(dates("0001", 5))[-1], (5, 27904, ""))


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Dynamics(unittest.TestCase):
    def test_positions(self):
        for j, t in enumerate((122, 282, 236, 135, 285)):
            w = "0"*j+"1"+"0"*(8-j)
            r = replay(w)
            self.assertTrue(r.promised)
            self.assertEqual(r.contact, t)
            self.assertEqual(r.pair, 7488 if j == 3 else None)
            self.assertEqual(r.triple_ends, 7489 if j == 3 else None)

    def test_delay(self):
        for m in (0, 1, 2):
            r = replay("0"*(5*m+3)+"1")
            self.assertEqual(r.hops, 57+91*m)
            self.assertEqual(r.triple_ends, 7489+11739*m)
        r = replay("")
        self.assertIsNone(r.first_high)
        self.assertEqual(r.pair, 19227)
        self.assertIsNone(replay("110011100", through=20000).pair)

    def test_counterexamples(self):
        a = replay("000111110")
        b = replay("1001")
        self.assertEqual((a.pair, a.fifo_drains, a.promised), (7488, False, False))
        self.assertEqual((b.pair, b.fifo_drains, b.promised), (None, True, False))


if __name__ == "__main__":
    unittest.main()
