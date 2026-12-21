import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_splice as splice


class SpliceTest(unittest.TestCase):
    def test_exact(self):
        splice.verify()

    def test_weighted(self):
        for b in (0, 1):
            for i in range(16):
                args = ((1, 2, 4, 8), i, b, splice.CODE[i] | 0x12100, 96)
                _, r = splice.replay(*args)
                self.assertEqual(r.phase, (i % 2) ^ b)
                self.assertEqual(r.tag, 1-((r.quotient >> r.phase) & 1))
                _, e = splice.replay(*args, diagnostic=True)
                self.assertEqual((r.tick, r.operand), (e.tick, e.operand))
                self.assertNotEqual(r.tag, e.tag)
                self.assertEqual(r.changed != e.changed, r.operand >= 4)
                if r.phase:
                    self.assertEqual(r.result ^ e.result, 2)

    def test_four_residues(self):
        for b in (0, 1):
            runs = [splice.replay((1, 2, 4), i, b)[1] for i in range(8)]
            self.assertEqual(len({r.raw & 15 for r in runs}), 4)
            for i in range(4):
                self.assertEqual(runs[i].raw & 15, runs[i+4].raw & 15)

    def test_python(self):
        args = ((1,), 1, 1, 31, 48)
        self.assertEqual(splice.replay(*args)[1], splice.replay(*args, backend="python")[1])

    def test_input(self):
        for args in ((3, 2, 5), (0, 16, 4), (1, -1, 5)):
            with self.assertRaises(ValueError):
                splice.payload(*args)
