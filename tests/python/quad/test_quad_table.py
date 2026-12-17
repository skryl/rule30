"""Independent ordinary and single-cell intervention replays."""

from itertools import product
from random import Random
import unittest

from research.general.orbits.orbits import sample
from research.quad.table import quad_table as m
from research.general.rule30.rule30 import Row


class TableTests(unittest.TestCase):
    def test_arbitrary_continuation(self):
        rng = Random(614)
        rail = [m.word(m.LINE[t % 46], 2) for t in range(m.TIME)]
        windows = [(t, t, 2) for t in range(m.TIME)]
        for a, b, q in product('01', repeat=3):
            top = m.word(rng.getrandbits(1800), 1800)
            raw = m.table(a+b) + m.MARK[int(q)] + top
            marker = m.MARK[int((a+b)[int(q)])]
            row = Row(raw, 0, '1', '100101')
            got = sample(row, windows+[(m.TIME, m.TIME, len(marker))])[1]
            self.assertEqual(got[:-1], rail)
            self.assertEqual(got[-1], marker)

    def test_independent_cells(self):
        base = m.initial(('00', '10'), 0)
        for a, b, q in product('01', repeat=3):
            p = (a+b, '10')
            x = m.initial(p, int(q))
            self.assertEqual((x.start, x.left, x.right), (base.start, base.left, '0'))
            changed = {x.start+i for i, (u, v) in enumerate(
                zip(x.data[:-42], base.data[:-42], strict=True)) if u != v}
            self.assertEqual(changed, {i for i, v in ((-65, a), (-18, b)) if v == '1'})
            out = 1 ^ int((a+b)[int(q)])
            self.assertEqual(m.replay(p, int(q))[1], out)
            for tag in ('a', 'b', 'write'):
                delta = tag in ('write', 'ab'[int(q)])
                self.assertEqual(m.replay(p, int(q), edit=(0, tag))[1], out ^ delta)

    def test_tail_and_late_write(self):
        for q in (0, 1):
            self.assertEqual(m.replay((), q, copies=9)[1], q ^ 1)
            self.assertEqual(m.replay((), q, copies=9, edit=(5, 'write'))[1], q)
            self.assertEqual(m.replay(('01', '00', '11'), q, copies=1)[1], 0)

    def test_remote_command(self):
        pre = m.rhythm.program('400=1 z00')
        p = ('10', '01')
        ref = m.initial(p, 0, pre)
        for q in (0, 1):
            x = m.initial(p, q, pre)
            self.assertEqual(x.left, m.road(0)[-x.start % m.PERIOD:] +
                             m.road(0)[:-x.start % m.PERIOD])
            self.assertEqual((x.start, x.left, x.right), (ref.start, ref.left, '0'))
            changed = {x.start+i for i, (u, v) in enumerate(
                zip(x.data, ref.data, strict=True)) if u != v}
            self.assertEqual(changed, {m.layout(p, pre)[0]} if q else set())
            self.assertEqual(m.replay(p, q, pre=pre)[1], 1 ^ q)
            self.assertEqual(m.replay(p, q, pre=pre, edit=(0, 'write'))[1], q)

    def test_bad_inputs(self):
        for pair in ('', '0', '01x', '02'):
            with self.assertRaises(ValueError):
                m.table(pair)
        with self.assertRaises(ValueError):
            m.replay((), 2)
        with self.assertRaises(ValueError):
            m.replay((), 1, edit=(2, 'write'))


if __name__ == '__main__':
    unittest.main()
