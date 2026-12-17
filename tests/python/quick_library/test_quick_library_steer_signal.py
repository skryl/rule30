import unittest

from research.quick_library.steer_signal.quick_library_steer_signal import DATA, first, replay


class SignalTest(unittest.TestCase):
    def test_windows(self):
        self.assertIsNone(first("10"+"1"*9))
        self.assertEqual(first("10"+"1"*9+"0"), 11)
        self.assertEqual(first("11"+"10"+"0"*10), 13)
        self.assertIsNone(first("110"+"1"*10))

    def test_replays(self):
        for w, turn, alarm in [
                (116152, 209, 418),
                (116152 ^ (1 << 113), None, None),
                (DATA, 264, 485),
                (DATA ^ (1 << 134), None, None),
                (0, None, None)]:
            with self.subTest(w=w):
                self.assertEqual(replay(w)[1:], (turn, alarm))

    def test_arrival(self):
        self.assertEqual(replay(DATA, 484)[1:], (264, None))
        self.assertEqual(replay(DATA, 485)[1:], (264, 485))

    def test_first_pass(self):
        for w in [19, 37, 69]:
            runner, turn, report = replay(w)
            self.assertEqual(turn, 11)
            self.assertIsNotNone(report)
