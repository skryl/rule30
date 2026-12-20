import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo_cascade as cascade
from research.general.orbits.orbits import EXE


class EchoCascadeTest(unittest.TestCase):
    def test_truth_table(self):
        for h in (0, 2):
            for u in (0, 1):
                for v in (0, 1):
                    for d in (0, 1):
                        op = cascade.Command(cascade.Op(u, v, 1, 2), d)
                        engine, (row,) = cascade.replay(h, [op])
                        first = u or 1-v
                        second = 1-first*d
                        keep = 0 if first else 2*h
                        self.assertEqual(row, (u, v, d, first, second, keep, second,
                                               keep+2 if second else 1))
                        if EXE.is_file():
                            self.assertNotEqual(engine, "python")

    def test_live_changes(self):
        program = [cascade.parse("011,2,3"), cascade.parse("010,1,1")]
        _, natural = cascade.replay(2, program)
        _, first = cascade.replay(2, program, flip=(0, 1))
        _, second = cascade.replay(2, program, flip=(0, 2))
        self.assertEqual([r.result for r in natural], [7, 8])
        self.assertEqual([r.result for r in first], [2, 3])
        self.assertEqual([r.result for r in second], [2, 3])
        self.assertEqual([r[0].second for r in (natural, first, second)], [1, 0, 1])

    def test_reference_and_errors(self):
        program = [cascade.parse("010,0,0")]
        self.assertEqual(cascade.replay(1, program, backend="python")[1],
                         cascade.replay(1, program)[1])
        with self.assertRaises(ValueError):
            cascade.replay(1, [])
        with self.assertRaises(ValueError):
            cascade.replay(1, program, flip=(1, 2))
        with self.assertRaises(ValueError):
            cascade.replay(1, [cascade.parse("012,1,1")])


if __name__ == "__main__":
    unittest.main()
