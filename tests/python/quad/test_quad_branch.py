"""Compare the proof schedule with an ordinary Rule 30 light cone."""

from itertools import product
import unittest

from research.quad.branch import quad_branch as m


class BranchTests(unittest.TestCase):
    def test_feedback(self):
        gs = m.program('c:inc,t10,dec 01 c:t00')
        pre = m.rhythm.program('40=1')
        zero = m.initial(gs, 0, pre)
        one = m.initial(gs, 1, pre)
        self.assertEqual((zero.left, zero.start, zero.right), (one.left, one.start, '0'))
        self.assertEqual([zero.start+i for i, (b, c) in enumerate(zip(zero.data, one.data, strict=True))
                          if b != c], [m.layout(gs, pre)[0]])
        for q in (0, 1):
            self.assertEqual(m.replay(gs, q, pre)[1], [1-q, q, q, 1-q, q, 1-q])
            self.assertEqual(m.replay(gs, q, pre, edit=(0, 'zero'))[1], [1-q, 1-q, 1-q, q, 1-q, q])
            for tag in ('a', 'b', 'write'):
                v = q ^ int(tag in ('write', 'ab'[q]))
                self.assertEqual(m.replay(gs, q, pre, edit=(1, tag))[1], [1-q, q, v, 1-v, v, 1-v])

    def test_all_lookup_inputs(self):
        gs = m.program('c 01 c')
        for q, tag in product((0, 1), (None, 'a', 'b', 'write')):
            edit = None if tag is None else (1, tag)
            v = (1-q) ^ int(tag in ('write', 'ab'[1-q]))
            self.assertEqual(m.replay(gs, q, copies=0, edit=edit)[1], [q, 1-q, v, 1-v])

    def test_multiple_comparisons(self):
        pre = m.rhythm.program('z00 4=0')
        gs = m.program('c:dec,inc,s00 10 c:s01 c')
        for q in (0, 1):
            self.assertEqual(m.replay(gs, q, pre, copies=1)[1], [1-q, 0, 1, 0, 1, 0])

    def test_inverse_tail(self):
        for cut, end, steps in ((-108, 211, 29), (290, 817, 145)):
            raw = '101110001'*40
            args = raw, cut, end, steps, (0, 1, 3, 2)
            a, b = m.rewind(*args), m.table.rewind(*args)
            n = max(len(a), len(b))
            def extended(bits):
                return m._outside(end-steps, len(bits)-cut, n-len(bits)) + bits
            self.assertEqual(extended(a), extended(b))

    def test_invalid(self):
        for text in ('c:', '00 011', 'c:wrong', 'c:t01,'):
            with self.assertRaises(ValueError):
                m.program(text)
        with self.assertRaises(ValueError):
            m.replay(m.program('c:dec'), 0)
        self.assertEqual(m.replay(m.program('c:dec'), 1, copies=0)[1], [1, 1])


if __name__ == '__main__':
    unittest.main()
