"""Ordinary Rule 30 light cones, followed by diagnostic interventions."""

from itertools import product
from random import Random
import unittest

from research.general.orbits.orbits import sample
from research.quad.tally import quad_tally as m
from research.general.rule30.rule30 import Row


class TallyTests(unittest.TestCase):
    def test_all_cards(self):
        rng = Random(913)
        line = 0x6CC399999999B30E6666666
        clock = [m.word(line >> (2*((44+t) % 46)) & 3, 2) for t in range(1955)]
        for op, q in product(m.ROUTES, (0, 1)):
            data = m.card(op, q)
            self.assertEqual(len(data), m.WIDTH)
            self.assertEqual((int(data[2435]), int(data[2467])), (q, q))
            if op not in ('gain', 'spend'):
                a, b = map(int, op)
                self.assertEqual((int(data[1145]), int(data[1144])), (a, b ^ q))
            raw = data + m.MARK[q] + m.word(rng.getrandbits(2200), 2200)
            v = int(op in ('00', 'spend'))
            delta = q if op == 'gain' else q-1 if op == 'spend' else 0
            end = m.TIME + 23*(v-q) + 46*delta
            windows = [(t, t, 2) for t in range(end)]
            windows.append((end, end, len(m.MARK[v])))
            got = sample(Row(raw, 0, '10', '11001'), windows)[1]
            self.assertEqual(got, clock[:end]+[m.MARK[v]])

    def test_absolute_background(self):
        base = m.initial(())
        self.assertEqual(len(base.left), 10096)
        for length in range(1, 6):
            x = m.initial(('s11',)*length)
            self.assertEqual(x.start, -5048*length)
            self.assertEqual(x.right, '0')
            self.assertTrue(all(x[k] == base[k] for k in range(x.start-11000, x.start)))

    def test_count_and_reads(self):
        for a, b in product('01', repeat=2):
            prog = 't'+a+b, 'inc', 't'+a+b, 's'+a+b, 'dec', 't00'
            q = int(a == b == '0')
            self.assertEqual(m.replay(prog)[1], [0, 0, 1, 1, 1+q, q, q])
        self.assertEqual(m.replay(('dec', 'dec', 'inc', 's00', 't01'))[1],
                         [0, -1, -2, -1, 0, 0])
        self.assertEqual(m.replay((), 11)[1], [i//2 for i in range(12)])

    def test_early_and_late_positive_probes(self):
        # 24 waits exceed the time to the first pair observation.
        prog = ('inc',)*24 + ('s01', 's11')
        self.assertEqual(m.replay(prog)[1][-3:], [24, 24, 24])
        for a, b in product('01', repeat=2):
            p = ('inc', 'inc', 't'+a+b, 's00')
            self.assertEqual(m.replay(p, edit=(2, 'zero'))[1], [0, 1, 2, 0, 1])

    def test_pair_response(self):
        for a, b in product('01', repeat=2):
            x = Row(m.card(a+b) + m.MARK[0], 0, '1', '01011')
            y = sample(x, [(1035, 1035, m.WIDTH)])[1][0]
            self.assertEqual(y[1144:1146], str(1-int(b))+a)
            for u, v in product('01', repeat=2):
                z = Row(y[:1144]+v+u+y[1146:])
                bit = sample(z, [(67, 67+1112, 1)])[1][0]
                self.assertEqual(int(bit), (1-int(u)) & int(v))

    def test_written_controls(self):
        p = 'inc', 's01', 'inc', 'dec', 't11'
        self.assertEqual(m.replay(p)[1], [0, 1, 1, 2, 1, 1])
        self.assertEqual(m.replay(p, edit=(1, 'reply'))[1], [0, 1, 2, 3, 2, 2])
        self.assertEqual(m.replay(p, edit=(2, 'gain'))[1], [0, 1, 1, 1, 0, 0])
        self.assertEqual(m.replay(p, edit=(3, 'spend'))[1], [0, 1, 1, 2, 2, 2])
        raw = m.card('spend', 1)+m.MARK[1]
        self.assertEqual(raw[2435], '1')
        got = sample(Row(raw), [(1886, 1886, len(m.MARK[1]))], flip=(0, 2435))[1][0]
        self.assertEqual(got, m.MARK[1])

    def test_invalid(self):
        for code in ('+', 't', 's0', 's02', 's111', 'x00'):
            with self.assertRaises(ValueError):
                m.initial((code,))
        for tag in ('zero', 'reply', 'gain', 'spend', 'other'):
            with self.assertRaises(ValueError):
                m.replay(('t01',), edit=(0, tag))


if __name__ == '__main__':
    unittest.main()
