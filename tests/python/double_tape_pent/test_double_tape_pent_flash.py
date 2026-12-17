"""Exact every-tick detectors inside five-state stationary loops."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.overview.double_tape_pent import LABEL, Loop, literal, table
from research.double_tape_pent.flash.double_tape_pent_flash import arithmetic, cut, detector, drive, literals, patch
from research.general.orbits.orbits import EXE, sample
from research.two_feedback.five.two_feedback_five import evaluate


class Local(unittest.TestCase):
    def test_pattern(self):
        words = [detector(q) for q in range(5)]
        self.assertEqual([len(w) for w in words], [4450, 4439, 4444, 4440, 4439])
        self.assertEqual(len({w[:4406] for w in words}), 5)
        for t in range(100):
            self.assertIn(44-cut(t)-51*t//5, range(129, 211))

    def test_invalid(self):
        for program in ((literal(1), table(range(5))), (Loop((140453,)*41),)):
            with self.assertRaises(ValueError):
                patch(program, 0)
        with self.assertRaises(ValueError):
            drive((0, 0), (1,))

    def test_empty(self):
        for q in range(5):
            part = literals([], q)
            self.assertEqual(part.events(1000), [])
            self.assertEqual((part.site, part.end), (-4874, 0))


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def check(self, part, flips=()):
        labels = part.labels(flips=flips)
        self.assertEqual(part.events(flips=flips),
                         [(part.period*i+part.elapsed, q) for i, q in enumerate(labels[1:])])
        self.assertEqual(len(part.row.data), 44-cut(part.end))
        return labels

    def test_binary(self):
        bits = (1, 0, 0, 1)
        part = literals(bits, 2)
        self.assertEqual(self.check(part), [2, 3, 2, 0, 0])
        self.assertEqual([int(v) for v in sample(part.row, [(6201*i+533, -249, 1)
                                                            for i in range(len(bits))])[1]], list(bits))
        for word in ((0, 1, 1, 1), (0, 1, 1, 0), (1, 1, 1, 1)):
            labels = self.check(part, drive(bits, word))
            self.assertEqual([LABEL[q] for q in labels], [evaluate(word[:i], 2) for i in range(5)])

    def test_arithmetic(self):
        self.assertEqual(self.check(arithmetic([3, 2])), [4, 3, 2])
        self.assertEqual(self.check(arithmetic([4, 3])), [4, 0, 4, 3])
        for x, y in ((0, 1), (2, 1), (3, 3)):
            part = arithmetic([x, y])
            labels = self.check(part)
            self.assertEqual(labels[1], min(x, 4))
            self.assertEqual(labels[-1] == 4, min(x, 4) <= y)

    def test_maps(self):
        part = patch([table((1, 2, 3, 4, 0))]*5, 0)
        self.assertEqual(self.check(part), [0, 1, 2, 3, 4, 0])
        small = patch([Loop(())], 4)
        self.assertEqual(len(self.check(small)), 2)


if __name__ == "__main__":
    unittest.main()
