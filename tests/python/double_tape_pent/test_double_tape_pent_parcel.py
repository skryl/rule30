"""Packed stage reports, single request bit, and real literal pins."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double.live_grid.double_live_grid import Instruction as I
from research.double_tape_pent.overview.double_tape_pent import LABEL
from research.double_tape_pent.parcel.double_tape_pent_parcel import block, global_stage, install, local
from research.general.orbits.orbits import EXE
from research.two_feedback.five.two_feedback_five import evaluate
from research.two_reach.first.two_reach_first import release


class Layout(unittest.TestCase):
    def test_blocks(self):
        self.assertEqual([len(block([0]*n).commands) for n in range(13)], [35]*12+[38])
        with self.assertRaises(ValueError):
            block([1]*13)
        with self.assertRaises(ValueError):
            block((1, 2))

    def test_source(self):
        p = (I("decX", 0, 1), I("halt"))
        for x in (0, 1, 2**100):
            words = tuple(local(p, 0, x, 0, 2))
            self.assertEqual(tuple(map(len, words)), (5, 350, 430))
            self.assertEqual([evaluate(sum(words[:k+1], ()), 3) == 0 for k in range(3)],
                             [False, x == 0, x <= 1])
            bits = global_stage(p, 0, x, 0, release(1, 1)-1)
            self.assertEqual(evaluate(bits, 3) == 0, x == 0)

    def test_empty(self):
        self.assertEqual(install([]).hits(), [])
        self.assertEqual(install([]).pins(), ())


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_stages(self):
        stages = ((0,)*5, (0, 0, 1, 0, 1), (1,)*12)
        p = install(stages)
        self.assertEqual(p.pins(), stages)
        self.assertEqual(p.events(), [(1443, 4), (9834, 0), (26835, 0)])
        self.assertEqual(p.installation.end, 3*8391+8610)
        self.assertEqual(p.installation.detect(38), [(2*8391+1482, 0)])

    def test_request(self):
        stages = tuple(local((I("halt"),), 0, 10**50, 0, 1))
        p, q = (install(stages, b) for b in (True, False))
        a, b = p.installation.row, q.installation.row
        self.assertEqual([a.start+i for i, (u, v) in
                          enumerate(zip(a.data, b.data, strict=True)) if u != v], [-2])
        self.assertEqual(p.pins(), stages)
        self.assertEqual(p.hits(), [1443, 9834])
        self.assertEqual(q.hits(), [])

    def test_later_reports(self):
        p = install([(0,)*5, (0, 0, 1, 0, 1), ()])
        original = p.events()
        for i in (0, 2):
            actual = p.events(flips=[p.coordinates[0][i]])
            self.assertEqual([t for t, _ in actual], [t for t, _ in original])
            self.assertEqual([q == r for (_, q), (_, r) in zip(original, actual, strict=True)],
                             [i == 2]*3)

    def test_edit(self):
        bits = (1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0)
        p = install([bits])
        self.assertEqual(p.pins(), (bits,))
        for i in (0, 6, 11, 12):
            t, q = p.events(flips=[p.coordinates[0][i]])[0]
            self.assertEqual(t, 8610+1443)
            self.assertEqual(LABEL[q], evaluate(bits[:i]+(1-bits[i],)+bits[i+1:], 3))


if __name__ == "__main__":
    unittest.main()
