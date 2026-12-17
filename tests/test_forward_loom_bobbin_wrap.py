from unittest import TestCase

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.wrap.forward_loom_bobbin_wrap import HIGH, survey, walk


class TestWrap(TestCase):
    def test_all_partial_consumptions(self):
        self.assertEqual([survey(k) for k in range(1, 5)], [
            (5, 3, 3, 1, 1, 0),
            (25, 19, 7, 7, 2, 0),
            (125, 1284, 223, 55, 3, 0),
            (625, 26576, 3602, 480, 9, 13),
        ])

    def test_identity(self):
        self.assertEqual(walk(HIGH, 1, (), HIGH, ()), (0, 0, 0))
        for n in (0, 1, 7, 25):
            self.assertEqual(drive(HIGH, (1,)*n), (HIGH, (1,)*n))

    def test_silent_sequence(self):
        # Five threes would erase at unchanged phases. Such a queue
        # cannot arise on the right of a self-crossing in this range.
        self.assertEqual(send(0, (3,)*5), (0, ()))
        with self.assertRaisesRegex(AssertionError, "erasure"):
            walk((0,), 0, (), (0,), (3,)*5)
