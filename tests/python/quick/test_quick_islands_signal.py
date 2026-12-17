import unittest

from research.quick.islands_signal.quick_islands_signal import frames, hits, replay
from research.quick.islands_grove.quick_islands_grove import coded, paired
from research.general.rule30.rule30 import words


class Signal(unittest.TestCase):
    def test_streams(self):
        self.assertEqual(list(frames(iter("11100011100111100"))), [(5, 0), (11, 1)])
        self.assertEqual(list(hits("101010010100")), [6, 11])
        for read in (frames, hits):
            self.assertEqual(list(read("")), [])
            with self.assertRaises(ValueError):
                list(read("0001x"))

    def test_small_tapes(self):
        for w in words(3):
            replay(w)
        self.assertEqual(replay("01000").alarms, ())

    def test_written(self):
        w = "11001100"
        self.assertEqual(replay(w).replies, ((2718, 1), (3678, 0)))
        a = replay(w, 10, True)
        self.assertEqual(a.changed, (2718, 3678))
        self.assertEqual(a.alarms, (3677,))
        self.assertEqual(replay(w, 15).changed, (3678,))
        with self.assertRaises(ValueError):
            replay(w, 11, True)
        with self.assertRaises(ValueError):
            replay(w, -1)

    def test_repeated(self):
        for n in range(3):
            x = replay("10001100"*n+"1100")
            self.assertEqual(tuple(b for _, b in x.replies), (0,)*n+(1,))
            self.assertEqual(x.alarms, (3840*n+1757,))

    def test_odd_mismatches(self):
        tape = coded(1, paired("111", "101"))
        self.assertEqual(replay(tape).replies, ((15198, 0), (18078, 1), (20958, 1)))
        edited = replay(tape, 54, True)
        self.assertEqual(edited.replies, ((15198, 1), (18078, 0), (20958, 0)))
        self.assertEqual(edited.changed, (15198, 18078, 20958))
