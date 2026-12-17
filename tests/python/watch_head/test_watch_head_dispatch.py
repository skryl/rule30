import itertools
import unittest

from research.general.orbits.orbits import sample
from research.watch_head.dispatch.watch_head_dispatch import BED, Input, replay


class Dispatch(unittest.TestCase):
    def test_common_controller(self):
        for m in (1, 3, 41):
            rails = set()
            for a, b, c, d in itertools.product(range(2), repeat=4):
                p = Input(m, a, b, c, d, 0x1b5)
                row = p.row
                self.assertEqual((row.left, row.right), (BED, "0"))
                self.assertEqual(row[-8*m], a)
                self.assertEqual([row[8*m+i] for i in range(4)], [b, c, d, 1])
                rails.add(row.data[:1+22*p.ticks])
                _, trace = replay(p)
                self.assertEqual(trace[1][0], a if b else (1-a if c else 1-d))
            self.assertEqual(len(rails), 1)

    def test_all_tables(self):
        for a, lo, hi in itertools.product(range(2), repeat=3):
            p = Input(2, a, (1-lo) & hi, lo & (1-hi), (1-lo) & (1-hi))
            _, trace = replay(p, 3, "python")
            self.assertEqual(trace[1][0], hi if a else lo)

    def test_transport(self):
        for a, d, m, extra in itertools.product(
                (0, 1), (0, 1), (1, 2, 13, 129), (0, 1, 0xff, 0xfa31c572a)):
            p = Input(m, a, 0, 1, d, extra)
            _, trace = replay(p, 24)
            self.assertEqual(trace[1], (1-a, a, d))
            self.assertEqual(trace[2], (a | (1-d), (1-a) & d, a & d))
            self.assertEqual(trace[3][0], 1 - (a & d))

    def test_selected_site_diagnostic(self):
        for a, d in itertools.product((0, 1), repeat=2):
            p = Input(13, a, 0, 1, d, 0xa4)
            # Only here, flip a physical operand after its arrival.
            # The second selector chooses the new record if a=1,
            # and the transported far datum when a=0.
            tick = p.ticks+5
            query = [(tick+5, -2, 1)]
            _, base = sample(p.row, query)
            for site in (-1, 1):
                _, edited = sample(p.row, query, flip=(tick, site))
                self.assertEqual(edited != base, site == 1-2*a)

    def test_ledger(self):
        p = Input(5, 1, 0, 1, 1, 0x514a3)
        _, trace = replay(p, 350)
        self.assertEqual(len(trace), 351)
        words = list(p.words(30))
        for i, w in enumerate(words):
            for j in range(i+1, 31):
                for _ in range(5):
                    w ^= (w >> 1 | w >> 2)
                self.assertEqual(words[j] >> (6*(j-i)), w)

    def test_invalid(self):
        for args in [(0, 1, 1, 1, 0), (1, 1, 0, 1, 2), (1, 1, 1, 1, 0, -1)]:
            with self.assertRaises(ValueError):
                Input(*args)
        with self.assertRaises(ValueError):
            replay(Input(1, 0, 0, 0, 0), 0)
