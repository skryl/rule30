from itertools import product
from pathlib import Path
import unittest

from research.compass.write import compass_label
from research.general.scanner_chain import scanner_chain as chain
from research.general.scanner_search import scanner_search as search


class ChainTest(unittest.TestCase):
    def test_compiler(self):
        # These tiny checks cover the whole recoding step. No transform has
        # access to more than one input. The middle value is never recoded.
        self.assertIn(chain.recipes(), Path("Rule30/CompassCompiler.lean").read_text())
        self.assertEqual(chain.javascript()+"\n", Path("docs/stationary-layout.mjs").read_text())
        slots = set()
        for g, f in product(range(16), repeat=2):
            m = chain.layout(g, f)
            slots.add(m.slot)
            word, first, second = chain.BASIS[m.slot]
            self.assertEqual(m.word, word)
            for a, b, c, change in product(range(2), repeat=4):
                x, y, op, z, read = m.program(a, b, c, change)
                v = chain.gate(first, int(x), int(y)) ^ (op == "I")
                self.assertEqual(v, chain.gate(g, a, b) ^ change)
                q = chain.gate(second, v, int(z)) ^ (read == "I")
                self.assertEqual(q, chain.gate(f, v, c))
        self.assertEqual(slots, set(range(8)))

    @unittest.skipUnless(search.EXE.is_file(), "build scanner_search first")
    def test_basis(self):
        for backend in ("auto", "scalar"):
            for w, g, f in chain.BASIS:
                self.assertEqual(search.chain(g, f, w, w+1, backend)[1], w)
                self.assertIsNone(search.chain(g, f ^ 1, w, w+1, backend)[1])

    def test_double_nand(self):
        for a, b, c in product(range(2), repeat=3):
            ordinary = chain.replay(7, 7, a, b, c)
            flipped = chain.replay(7, 7, a, b, c, flip=True)
            compare = chain.replay(7, 7, a, b, c, invert=True)
            self.assertEqual(ordinary[1], f"{a}{b}S{c}S")
            self.assertEqual(ordinary[2][:4], flipped[2][:4])
            self.assertNotEqual(flipped[2][2], compare[2][2])
            self.assertEqual(flipped[2][3:], compare[2][3:])
            self.assertEqual(ordinary[2][-1] != flipped[2][-1], bool(c))

    def test_label(self):
        for bits, answer in (("111", [11489]), ("011", [])):
            p = chain.layout(7, 7).program(*map(int, bits))
            self.assertEqual(compass_label.replay(1886975, p+"SI", "SI"), answer)


if __name__ == "__main__":
    unittest.main()
