"""Exact every-tick selection by pass duration on one physical input."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.overview.double_tape_pent import LABEL, Loop, literal, table
from research.double_tape_pent.flash.double_tape_pent_flash import cut
from research.double_tape_pent.tempo.double_tape_pent_tempo import literals, patch, plan
from research.general.orbits.orbits import EXE
from research.two_feedback.five.two_feedback_five import evaluate


class Local(unittest.TestCase):
    def test_lengths(self):
        p = tuple(plan((0, 1, 0, 1), (0, 1, 1, 0)))
        self.assertEqual([op.period for op in p], [6201, 6566, 6566, 6201])
        self.assertEqual([op.drift for op in p], [434, 464, 464, 434])

    def test_validation(self):
        with self.assertRaises(ValueError):
            literals((0,), (1, 0))
        with self.assertRaises(ValueError):
            literals((1,), (2,))
        with self.assertRaises(ValueError):
            patch([Loop((140453,)*41)], 0)

    def test_empty(self):
        for q in range(5):
            p = patch([], q)
            self.assertEqual(p.end, 0)
            self.assertEqual(p.events(False), [])
            self.assertEqual(p.events(True), [])


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def check(self, p, mask, flips=()):
        labels = p.labels(flips=flips)
        for family in (0, 1):
            self.assertEqual(p.events(family, flips=flips),
                             [(6201*i + 365*sum(mask[:i]) + 1053 + 65*e, q)
                              for i, (e, q) in enumerate(zip(mask, labels[1:], strict=True))
                              if e == family])
        self.assertEqual(p.end, 6201*len(mask) + 365*sum(mask))
        self.assertEqual(len(p.row.data), 44-cut(p.end))
        return labels

    def test_marked(self):
        bits = (1, 0, 0, 1)
        mask = (0, 1, 1, 0)
        p = literals(bits, mask, 2)
        self.assertEqual(self.check(p, mask), [2, 3, 2, 0, 0])
        self.assertEqual(p.pins(), list(bits))
        flips = [(p.starts[i]+533, -249) for i in (0, 1, 3)]
        actual = (0, 1, 0, 0)
        self.assertEqual(p.pins(flips=flips), list(bits))
        labels = self.check(p, mask, flips)
        self.assertEqual([LABEL[q] for q in labels], [evaluate(actual[:i], 2) for i in range(5)])

    def test_spectrum(self):
        from research.double_tape_pent.arithmetic.double_tape_pent_arithmetic import bank

        p = patch([Loop(()), *bank(3), *bank(2), table([4]*5),
                   literal(0), Loop((140453,)*2)], 1)
        costs = (0, 40, 40, 10, 5, 2)
        labels = p.labels()
        self.assertEqual(p.spectrum(),
                         [(p.starts[i]+988+13*k, k, labels[i+1]) for i, k in enumerate(costs)])
        self.assertEqual(p.detect(2), [(p.starts[-2]+1014, labels[-1])])
        with self.assertRaises(ValueError):
            p.detect(41)

    def test_arbitrary_tables(self):
        p = patch([table([3]*5), literal(0), table([0]*5)], 4)
        self.assertEqual(self.check(p, (1, 0, 1)), [4, 3, 2, 0])


if __name__ == "__main__":
    unittest.main()
