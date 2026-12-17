import unittest

from research.flare.scrub.flare_scrub import DROP, VETO, board, replay, sample, word


class Scrub(unittest.TestCase):
    def test_initial(self):
        for prepared, value in enumerate((
                0x260005c1cdcca43cbe710b5bcb4841f4627477be478,
                0x27d068b030a2643cbe710b5bcb4841f4627477be478)):
            self.assertEqual(word(prepared, True), value)
            self.assertEqual(word(prepared, False), value ^ (1 << 166))

    def test_western_drop(self):
        def strip(prepared, on):
            return sample(board(prepared, on), [(5, -5, 203)])[1][0]
        start, quiet, lost = strip(False, True), strip(False, False), strip(True, True)
        self.assertEqual(lost, quiet[:184]+start[184:])
        self.assertEqual([i-5 for i in range(203) if lost[i] != start[i]],
                         [175, 176, 177, 178])
        self.assertEqual([i-5 for i in range(203) if lost[i] != quiet[i]], [179, 180])

    def test_continuation(self):
        windows = [(t, -32, 352) for t in (6, 9, 11, 30, 75, 99, 380)]
        for more in ((), VETO):
            left = sample(board(False, True), windows, flips=DROP+more)[1]
            right = sample(board(True, True), windows, flips=more)[1]
            self.assertEqual(left, right)

    def test_receipt(self):
        for l in (False, True):
            p = replay(l, False)
            self.assertEqual((p[1][0], p[1][2], p[2]), ("0", "1", None))
        for l, edits in ((False, ()), (True, ()), (False, DROP)):
            p = replay(l, True, edits)
            self.assertEqual((p[1][0], p[1][2], p[2]), ("1", "0", 380))
            self.assertIsNone(replay(l, True, edits+VETO)[2])

    def test_scalar(self):
        for edits in (DROP, DROP+VETO):
            a = replay(flips=edits, backend="python", through=400)
            b = replay(flips=edits, through=400)
            self.assertEqual(a[1:], b[1:])
