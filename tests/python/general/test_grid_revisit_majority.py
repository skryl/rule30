import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority as m


class MajorityTest(unittest.TestCase):
    def test_templates_and_bounds(self):
        for n in (0, 1, 2, 3, 13):
            t = m.template(n)
            self.assertEqual(t.start+len(t.data)-1, 1803+9476*n)
            self.assertEqual(len(t.left), 632)
            self.assertTrue(all(t[m.pin(n, j)] == 0 for j in range(n)))
            for k in (0, 1, n, n+1, n+2):
                self.assertLessEqual(m.cutoff(n, k), 3796+18960*n)
        with self.assertRaises(IndexError):
            m.pin(3, 3)
        with self.assertRaises(ValueError):
            m.cutoff(1, -1)

    @unittest.skipUnless(m.PIN.is_file() and m.EXE.is_file(), "needs native runners")
    def test_independent_sites(self):
        plan = m.layout(3)
        base = plan.load("000")
        for j, word in enumerate(("100", "010", "001")):
            row = plan.load(word)
            self.assertEqual((base.start, base.left, base.right, len(base.data)),
                             (row.start, row.left, row.right, len(row.data)))
            self.assertEqual([base.start+i for i, (x, y) in enumerate(zip(base.data, row.data))
                              if x != y], [m.pin(3, j)])
        with self.assertRaises(ValueError):
            plan.load("01")

    @unittest.skipUnless(m.PIN.is_file() and m.EXE.is_file(), "needs native runners")
    def test_majority(self):
        for n in range(4):
            plan = m.layout(n)
            for bits in product("01", repeat=n):
                word = "".join(bits)
                row = plan.load(word)
                report = m.watch(row, plan.deadline+32)
                self.assertNotEqual(report.engine, "python")
                self.assertEqual(report.result, 2*word.count("1") > n)
                if report.result:
                    tick = 4+1896*(1+9*n+word.count("0"))+1440
                    self.assertLessEqual(report.first, tick)
                    self.assertEqual(m.sample(row, [(tick, -12, 1), (tick+12, 0, 1)])[1],
                                     ["1", "0"])
                else:
                    self.assertEqual(m.sample(row, [(plan.deadline+32, 0, 1)])[1], ["1"])

    @unittest.skipUnless(m.PIN.is_file() and m.EXE.is_file(), "needs native runners")
    def test_cutoffs(self):
        for word, k in [("0", 0), ("01", 1), ("11", 3), ("", 0)]:
            self.assertEqual(m.replay(word, k).result, word.count("1") >= k)
        self.assertTrue(m.zero("00").result)
        self.assertFalse(m.zero("01").result)
        self.assertEqual(m.replay("", 0, backend="python").first, m.replay("", 0).first)


if __name__ == "__main__":
    unittest.main()
