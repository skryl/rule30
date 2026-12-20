from unittest import TestCase

from research.general.complexity import residues as r
from research.general.rule30.rule30 import words


class ResidueProjectionTest(TestCase):
    def test_literal_templates(self):
        for bits in words(5):
            panel = r.panel(len(bits))
            for m in (2, 3):
                row = panel.row(bits, m)
                commands = "".join(x*(m-1)+"0"*(4-m) for x in bits)+"000"
                direct = r.trio.install(commands)
                self.assertEqual(row.data, direct.data[-len(row.data):])
                self.assertEqual((row.start, row.left, row.right), (panel.site-panel.tick, "0", "0"))
                self.assertEqual(len(row.data), 636*len(bits)+652)
                self.assertEqual(panel.predict(bits, m)[1], int(bits.count("1") % m != 0))

    def test_each_variable(self):
        n = 11
        panel = r.panel(n)
        for m in (2, 3):
            for i in range(n):
                row = panel.row("0"*i+"1"+"0"*(n-i-1), m)
                delta = {row.start+j for j, (a, b) in enumerate(zip(panel.template, row.data)) if a != b}
                self.assertEqual(delta, set(panel.pins(m)[i]))
                self.assertEqual(len(delta), m-1)
                self.assertTrue(all(row.data[j-row.start] == "1" for j in delta))

    def test_replay(self):
        for bits in ("011100", "1101101", "0"*11+"1"):
            for m in (2, 3):
                self.assertEqual(r.panel(len(bits)).predict(bits, m, "python")[1],
                                 int(bits.count("1") % m != 0))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            r.panel(-1)
        for bits, m in (("", 2), ("12", 2), ("01", 5)):
            with self.assertRaises(ValueError):
                r.panel(2).row(bits, m)
