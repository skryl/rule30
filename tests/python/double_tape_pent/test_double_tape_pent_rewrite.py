from itertools import product
from unittest import TestCase

from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass, install, replay
from research.general.orbits.orbits import sample


class Rewrite(TestCase):
    def test_corridor(self):
        k = 37
        for d, q in product(range(2), repeat=2):
            p = Pass(k, d)
            x = install([p], q, left="101", right="1100")
            windows = [(i, -4-2*k+i, 4+2*(k-i)) for i in range(k+1)]
            _, words = sample(x, windows+[(p.date, p.site, 1)])
            self.assertEqual(words[:-1], [f"{d}"+(2*(k-i)+1)*"0"+f"{q}1"
                                         for i in range(k+1)])
            self.assertEqual(words[-1], str(d ^ q))

    def test_chain(self):
        ps = [Pass(k, d) for k, d in [(0, 0), (1, 1), (101, 0), (303, 1)]]
        x, y = (install(ps, q) for q in range(2))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data))
                          if a != b], [-2])
        for q in range(2):
            trace = replay(ps, q, left="11", right="010")
            self.assertEqual([a.returned for a in trace], [q, q ^ 1, q ^ 1, q])
            for i in range(len(ps)):
                altered = replay(ps, q, edits={i})
                self.assertEqual([a.returned for a in altered],
                                 [a.returned ^ (j >= i) for j, a in enumerate(trace)])
                self.assertEqual([a.written for a in altered],
                                 [a.written ^ (j > i) for j, a in enumerate(trace)])

    def test_erase_old_control(self):
        p = Pass(7, 1)
        for q in range(2):
            row = install([p], q)
            # Any material east of the lone high guard is irrelevant.
            edits = [(p.date, p.site+2+i) for i in range(200)]
            windows = [(p.period, -2, 12 if q == 0 else 2)]
            self.assertEqual(sample(row, windows)[1], sample(row, windows, flips=edits)[1])

    def test_optional_payload(self):
        p = Pass(11, 0, (140453,)*3)
        self.assertEqual(p.period, 3209+121+219)
        for q in range(2):
            record, = replay([p], q)
            self.assertEqual((record.issued, record.answer), (2+q, q))
            self.assertEqual(record.returned, 4-q)
        for k, d in [(-1, 0), (1, 2)]:
            with self.assertRaises(ValueError):
                Pass(k, d)
