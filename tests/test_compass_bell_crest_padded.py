"""Program installation, passive frame reads and continuous detection."""
import unittest

from research.compass_bell.crest_padded import compass_bell_crest_padded as p
from research.general.rule30.rule30 import Program, words


class PaddedTest(unittest.TestCase):
    def test_layout(self):
        for prog, mark in ((Program(("11",)), 0),
                           (Program(("10", "1")), 1),
                           (Program(("100", "010", "0")), 2)):
            for w in words(4):
                z = p.address(prog, mark, w)
                self.assertEqual(len(z), 3*(p.offset(prog, len(w), len(prog.rules))+len(w)))
                self.assertEqual(z[len(z)-3*len(w)::3], w)
                for d in range(len(prog.rules)):
                    i = p.offset(prog, len(w), d)
                    j = p.offset(prog, len(w), d+1)
                    u = z[3*i+1:3*j:3]
                    self.assertEqual(len(u), p.width(prog)**d*max(1, len(w)))
                    self.assertEqual(u[len(w):], "0"*(len(u)-len(w)))

    def test_generated(self):
        got = p.replay(Program(("01", "1")), 1, "10", 2, "python")
        self.assertEqual((got.patch, got.command, got.generation), (7582, 3, 1))
        self.assertEqual((got.sign, got.alarm), (583, 612))
        self.assertEqual(got.decoded, ((0, "10"), (0, "01--")))

    def test_silence(self):
        got = p.replay(Program(("10", "1")), 1, "10", 2, "python")
        self.assertEqual((got.command, got.sign, got.alarm), (None, None, None))
        self.assertEqual(got.decoded, ((0, "10"), (0, "10--"), (0, "10------")))
        empty = p.replay(Program(("1",)), 0, "", 1, "python")
        self.assertEqual(empty.decoded, ((0, "-"), (0, "--")))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            p.replay(Program(("1", "1")), 0, "0", 1, "python")
        with self.assertRaises(ValueError):
            p.replay(Program(("1",)), 0, "0", -1, "python")


if __name__ == "__main__":
    unittest.main()
