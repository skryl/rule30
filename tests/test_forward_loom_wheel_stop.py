import os
import unittest

from research.forward_loom.wheel_stop.forward_loom_wheel_stop import DECISION, LEFT, PERIOD, TEST, board, matches, replay


class WheelStopTests(unittest.TestCase):
    def test_station(self):
        column = ["0"]*(DECISION+1)
        self.assertFalse(matches("".join(column)))
        column[0] = column[152905] = "1"
        self.assertEqual(matches("".join(column)), (0,))
        self.assertFalse(matches("".join(column[:-1])))
        column[359655] = "1"
        self.assertFalse(matches("".join(column)))
        column[-1] = "1"
        self.assertEqual(matches("".join(column)), (0,))

    def test_shift(self):
        s = "1"+"0"*152904+"1"+"0"*(DECISION-152905)
        self.assertEqual(matches("0"*8+s), (8,))

    def test_errors(self):
        for args in ((1, 2), (1, 0, (-1,)), (1, 0, (1, 2))):
            with self.assertRaises(ValueError):
                board(*args)
        with self.assertRaises(ValueError):
            replay(0, 0, (), flip=0)

    @unittest.skipUnless(os.getenv("WHEEL_STOP_FULL") == "1",
                         "set WHEEL_STOP_FULL=1 to generate the multi-million-cell patch")
    def test_all_ticks(self):
        self.assertEqual(len(LEFT), 101)
        self.assertEqual(board(0, 0).left, board(1, 0, (1,)).left)
        normal = replay(1, 0, (1,))
        changed = replay(1, 0, (1,), flip=0)
        early = replay(0, 0, (1,))
        self.assertEqual(normal.starts, (PERIOD+TEST,))
        self.assertEqual(normal.children, (1, 0, 0))
        self.assertEqual(changed.starts, ())
        self.assertEqual(changed.children, (1, 0, 1))
        self.assertEqual(early.packets[0], "00")
        self.assertEqual(early.starts, ())
