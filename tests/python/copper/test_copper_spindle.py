from itertools import product
from unittest import TestCase

from research.copper.spindle.copper_spindle import generated, reaches, replay, source


class TestSpindle(TestCase):
    def test_track(self):
        for n in range(5):
            for letters in product("01", repeat=n):
                w = "".join(letters)
                self.assertEqual(reaches(w), w.count("1")%2 == 0)

    def test_tag(self):
        for word in ("", "0", "1", "10", "11", "01001"):
            _, _, bit = generated(word)
            self.assertEqual(bit == "1", reaches(word))

    def test_disjoint(self):
        for n in range(1, 6):
            base = source("0"*n)

            def mask(word):
                data = source(word)
                self.assertEqual(len(data), len(base))
                return {i for i, (a, b) in enumerate(zip(base, data)) if a != b}

            cells = set()
            for j in range(n):
                bits = mask("0"*j+"1"+"0"*(n-j-1))
                self.assertEqual(len(bits), 10)
                self.assertFalse(cells & bits)
                cells.update(bits)
            self.assertEqual(mask("1"*n), cells)

    def test_causal(self):
        for word, edit in product("01", (None, 1)):
            v = replay(word, edit=edit)
            self.assertEqual(v.phases, "1"+str(int(word)^(edit is None)))
            self.assertEqual(v.closing, str(int(word)^(edit is not None)))
            self.assertNotEqual(v.generated, word)
