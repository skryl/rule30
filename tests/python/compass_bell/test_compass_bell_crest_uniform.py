"""Check the four-residue graph against direct cyclic tag passes."""
import unittest

from research.compass_bell.crest_uniform import compass_bell_crest_uniform as a
from research.general.rule30.rule30 import Program, words


class UniformTest(unittest.TestCase):
    def test_first_depth(self):
        for rules in [("1",), ("101", ""), ("10", "01", ""),
                      ("10", "01101001", ""), ("101000", "11", "101000", ""),
                      a.EXAMPLE.rules]:
            p, mark = Program(rules), len(rules)-1
            layers = a.routing(p, mark)
            self.assertLessEqual(len(layers), len(rules)**4)
            for w in words(5):
                slots = a.requests(p, layers, w)
                _, source = a.source(p, mark, w, len(layers))
                if source is None:
                    self.assertNotIn("1", slots)
                else:
                    i = slots.index("1")
                    self.assertLessEqual(a.padded.offset(p, len(w), source), i)
                    self.assertLess(i, a.padded.offset(p, len(w), source+1))

    def test_same_population(self):
        self.assertEqual(a.residues(a.EXAMPLE, 3), (2, 2))
        self.assertEqual(list(map(len, a.routing(a.EXAMPLE, 3))), [64, 192])
        x = a.replay(a.EXAMPLE, 3, "01", 1, "python")
        self.assertEqual((x.command, x.generation, x.sign, x.alarm), (3, 1, 583, 612))
        self.assertEqual(x.decoded[1], (2, "----------1111110000"))
        y = a.replay(a.EXAMPLE, 3, "10", 1, "python")
        self.assertEqual((y.command, y.generation, y.sign, y.alarm), (None,)*4)
        self.assertEqual(y.decoded[1], (2, "101000--------------"))
        self.assertEqual((x.patch, y.patch), (21358, 21358))

    def test_pilot(self):
        result = a.replay(Program(("10", "01", "")), 2, "100", 0, "python")
        self.assertEqual((result.height, result.generation, result.sign), (3, 2, 2585))

    def test_reject(self):
        for rules in [("1", "10", ""), ("0", "1", "")]:
            with self.assertRaises(ValueError):
                a.routing(Program(rules), 2)
        with self.assertRaises(ValueError):
            a.routing(a.EXAMPLE, 4)


if __name__ == "__main__":
    unittest.main()
