import unittest
from itertools import product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.post.transit_post import alarm, circuit, crossing, pulse, register
from research.transit.sense.transit_sense import advance


class PostTest(unittest.TestCase):
    def test_words(self):
        for m in range(1, 9):
            reg = register(m)
            for w, b in product(range(1 << m), range(2)):
                n = 4 + 2*(w % 4)
                a = pulse(m, n, w, b, 0x18F ^ w)
                a.replay("python")
                self.assertEqual(a.value, (w-b) % (1 << m))
                if w:
                    j = (w & -w).bit_length()-1
                    self.assertEqual(a.hit, crossing(reg.depth[j]))

    def test_operand_independent_memory(self):
        n = 32
        for w in (0x530, 0x6E0, 0x800, 0xFFF):
            u, v = pulse(12, n, w, 0, 0), pulse(12, n, w, 1, 0xF33)
            j = (w & -w).bit_length()-1
            pos = u.marker-register(12).depth[j]
            self.assertEqual(u.marker, v.marker)
            self.assertEqual(u.hit, v.hit)
            self.assertEqual((u.seed ^ v.seed) % (1 << (u.marker+2*n-1)), 0)
            a, b = u.seed, v.seed
            for _ in range(n+u.hit+1):
                self.assertEqual((a ^ b) % (1 << pos), 0)
                a, b = advance(a, 1), advance(b, 1)

    def test_circuit(self):
        for i, c, word in product(range(9), range(2), range(4)):
            a, b = (circuit(i, 6, c, 5, 28 | word, s, s*0xFA) for s in range(2))
            self.assertEqual((a.value, b.value), (c, 1-c))
            self.assertEqual((a.seed ^ b.seed) % (1 << (a.marker+11)), 0)
            a.replay("python")
            b.replay("python")

    def test_blank(self):
        for code in (0b100, 0b011):
            x = code << 500
            for s in range(250):
                self.assertFalse(alarm(x >> (500-2*s) & 7))
                x = advance(x, 1)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        for i, b in product(range(12), range(2)):
            word = 0xAB5 << i & 4095
            pulse(12, 32, word, b, 0x8F0).replay()
            circuit(i, 32, i % 2, 20, 0x93D7A, b, 0xAE).replay()


if __name__ == "__main__":
    unittest.main()
