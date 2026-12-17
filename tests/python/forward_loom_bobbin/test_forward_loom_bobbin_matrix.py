import unittest

from research.forward_loom_bobbin.matrix.forward_loom_bobbin_matrix import (
    GROUP, classify, gate, decode, domain, encode, pos, replay,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row, words


class Matrix(unittest.TestCase):
    def test_header_and_bits(self):
        for w in words(7):
            row = encode(w)
            raw, root = decode(row)
            self.assertEqual(raw, w)
            self.assertEqual(root, GROUP*(len(w)//5+3)+1+len(w) % 5)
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
        for i in range(32):
            x = f"{i:05b}"[::-1]
            for tail in ("0000", "00010"*5+"0000", "00000"*3+"0000"):
                w = "00000"+x+tail
                self.assertTrue(domain(w))
                self.assertEqual(classify(w), gate(i))


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Dynamics(unittest.TestCase):
    def test_entire_table(self):
        for i in range(32):
            r = replay(f"{i:05b}"[::-1]+"0000")
            self.assertTrue(r.promised)
            self.assertEqual(r.fifo_drains, r.pair is not None)
            expected = 5148 if i == 0 else 1794 if i == 8 else 1729
            self.assertEqual(r.pair, expected if gate(i) else None)

    def test_delayed_launch(self):
        for m in (0, 1, 4):
            for case, t in (("00010", 1795), ("11010", 1730), ("01010", None)):
                r = replay("00000"*m+case+"00010"*5+"0000")
                self.assertEqual(r.triple_ends, t+1677*m if t else None)
                self.assertTrue(r.promised)
                self.assertEqual(r.fifo_drains, t is not None)
        self.assertIsNone(replay("111110000", through=20000).pair)

    def test_counterexamples(self):
        for m in (0, 2, 4):
            a = replay("00010"+"00000"*m+"1000")
            b = replay("10111"+"00000"*m+"0100")
            self.assertEqual((a.pair, a.fifo_drains, a.promised), (1794, False, False))
            self.assertEqual((b.pair, b.fifo_drains, b.promised), (None, True, False))


if __name__ == "__main__":
    unittest.main()
