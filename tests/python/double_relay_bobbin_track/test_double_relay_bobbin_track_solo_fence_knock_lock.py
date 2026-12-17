from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import SITE, flash
from research.double_relay_bobbin_track.solo_fence_knock.double_relay_bobbin_track_solo_fence_knock import assemble, replay
from research.double_relay_bobbin_track.solo_fence_knock_lock.double_relay_bobbin_track_solo_fence_knock_lock import carrier, column, defect, interrupt
from research.general.rule30.rule30 import Row, words


class LockTests(TestCase):
    def test_pinned(self):
        for east in words(3):
            row = carrier(east)
            self.assertIsNone(defect(row, 0, 500, 155))
            self.assertEqual(column(row, 600), "".join(str(flash(t)) for t in range(600)))
        self.assertTrue(all(defect(row, 0, 155, p) is not None for p in range(1, 155)))

    def test_change(self):
        for d in (310, 621, 1000):
            row = interrupt(d, "1001")
            expected = "".join(str(flash(t)) for t in range(d)) + str(1 - flash(d))
            self.assertEqual(column(row, d + 1), expected)
            self.assertEqual(defect(row, 0, d + 1, 155), d - 155)
            self.assertIsNone(defect(row, d + 1, d + 201, 155))

    def test_late(self):
        for start in (0, 7, 22):
            board = assemble("1001001", ((400, 12),), "0" * start)
            col, ((receipt, _),) = replay(board)
            self.assertEqual(col[receipt - 2:receipt], "00")
            self.assertEqual(col[start:start + 399], "".join(str(flash(t)) for t in range(399)))
            for p in range(1, 200):
                self.assertIsNotNone(defect(board.row, 13, receipt, p))
            # Repeating the same starting block cannot preserve the visit.
            if start == 0:
                right = "".join(str(board.row[i]) for i in range(SITE + 1, SITE + 8))
                periodic = Row(right, SITE + 1, left=carrier().left)
                self.assertNotEqual(column(periodic, receipt)[-2:], "00")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            defect(carrier(), 0, 88, 0)
        with self.assertRaises(ValueError):
            interrupt(-1)
