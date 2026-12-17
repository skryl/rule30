from itertools import product
import unittest

from research.general.recurrent_program.recurrent_direct import load, replay


class DirectTests(unittest.TestCase):
    def test_loop(self):
        for g, h in product((0, 1), repeat=2):
            for item in replay(load(g, h), 48):
                self.assertEqual((item.sent, item.stored), (g, h))
                self.assertEqual((item.command, item.memory), (g, h))
                self.assertEqual(item.output, g ^ h)
                g, h = 1-g, item.output

    def test_direct(self):
        for g, h, e, f in product((0, 1), repeat=4):
            row = load(g, h)
            a, b = replay(row, 2, 0, e, f)
            self.assertEqual((a.sent, a.command, a.memory), (g ^ e, g ^ e, h))
            self.assertEqual(a.output, g ^ e ^ h ^ f)
            self.assertEqual(b.command, g & h if e else 1-g)
            self.assertEqual(b.memory, g | h if e else h ^ g ^ (f & g))
            self.assertEqual(b.output, b.command ^ b.memory)


if __name__ == "__main__":
    unittest.main()
