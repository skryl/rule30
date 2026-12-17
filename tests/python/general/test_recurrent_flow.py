from itertools import product
import unittest

from research.general.recurrent.recurrent_flow import load, replay


class FlowTests(unittest.TestCase):
    def test_seed(self):
        base = load(0, 0)
        for g, h in product((0, 1), repeat=2):
            row = load(g, h)
            self.assertEqual((row[21], row[24]), (g, h))
            self.assertEqual(row.left, base.left)
            self.assertEqual(row.right, base.right)
            self.assertEqual({i for i in range(-272, 256) if base[i] != row[i]},
                             {j for j, b in [(21, g), (24, h)] if b})

    def test_feedback(self):
        for g, h in product((0, 1), repeat=2):
            stream = replay(load(g, h), 88)
            for r in stream:
                self.assertEqual((r.gate, r.old), (g, h))
                self.assertEqual((r.received, r.retained), (g, h))
                self.assertEqual((r.complement, r.output), (1-h, g ^ h))
                g, h = 1-g, r.output

    def test_independent_controls(self):
        for g, h, e, f in product((0, 1), repeat=4):
            row = load(g, h)
            ref = replay(row, 40)
            for k in (0, 3, 31):
                a = ref[k].gate
                b = ref[k].old
                alt = replay(row, 40, k, e, f)[k]
                self.assertEqual(alt.gate, a ^ e)
                self.assertEqual(alt.received, a ^ e)
                self.assertEqual(alt.retained, b)
                self.assertEqual(alt.complement, 1 ^ b ^ f)
                self.assertEqual(alt.output, a ^ e ^ b ^ f)

    def test_readout_alone(self):
        for g, h in product((0, 1), repeat=2):
            row = load(g, h)
            a, b = replay(row, 2, 0, output=True)
            self.assertEqual(a.output, g ^ h ^ 1)
            self.assertEqual(b.retained, g ^ h)

    def test_restored_interface(self):
        base = replay(load(0, 0), 16)
        for g, h in product((0, 1), repeat=2):
            row = load(g, h)
            ordinary = replay(row, 72)
            reset = replay(row, 72, 0, gate=True)
            for i, ref in enumerate(base):
                item = reset[56+i]
                self.assertEqual((item.gate, item.old, item.received, item.retained, item.output),
                                 (ref.gate, ref.old, ref.received, ref.retained, ref.output))
            if not g:
                self.assertEqual([v.gate for v in ordinary[1:]], [v.gate for v in reset[1:]])


if __name__ == "__main__":
    unittest.main()
