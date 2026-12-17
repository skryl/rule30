import unittest
from itertools import product

from research.cyclic.scan_vote.cyclic_scan_vote import commands, header, prepare, proof, replay


class VoteTests(unittest.TestCase):
    def test_boundaries(self):
        for a, b, e in product((0, 1), repeat=3):
            self.assertEqual(proof(a, b, e)[0], header(a, b, e))
            for tail in ("0", "1", "001110"):
                _, q = replay(f"{a}{b}", e, tail=tail, backend="python")
                self.assertEqual(q, [e, int(a+b+e >= 2)])

    def test_stream(self):
        text = "011000011110"
        for bit in (0, 1):
            _, q = replay(text, bit, target="1101101001", tail="1101")
            self.assertEqual(q, [bit, bit, bit, 0, 0, 1, 1])
        _, q = replay(text, 0, flip=0)
        self.assertEqual(q, [0, 1, 1, 0, 0, 1, 1])
        self.assertEqual(replay("", 1)[1], [1])

    def test_intervention(self):
        for k in range(16):
            _, q = replay("01"*16, 1, flip=k)
            self.assertEqual(q, [1]*(k+1)+[0]*(16-k))

    def test_invalid(self):
        for bad in ("01q", "0"):
            with self.assertRaises(ValueError):
                commands(bad)
        with self.assertRaises(ValueError):
            prepare(commands("11"), "1")
        with self.assertRaises(ValueError):
            replay("00", 2)


if __name__ == "__main__":
    unittest.main()
