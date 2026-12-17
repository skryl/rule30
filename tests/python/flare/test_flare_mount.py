import unittest

from research.flare.forest.flare_forest import positions
from research.flare.mount.flare_mount import age, encode, period, replay, space, unage
from research.general.rule30.rule30 import words


class MountedQueue(unittest.TestCase):
    def test_coordinates(self):
        for j in range(8):
            for w in words(6):
                self.assertEqual(unage(age(j, w)), (j, w))
        for rules, ticks in [(("",), 2), (("1",), 4), (("00", ""), 4), (("111",), 16)]:
            self.assertEqual(period(rules), ticks)

    def test_two_consumed_writes(self):
        launches, alarms = replay(("10", ""), "1")
        self.assertEqual([(a.tick, a.tape) for a in launches],
                         [(0, "1"), (68, "10"), (76, "0"), (124, "")])
        self.assertEqual(alarms, (44083, 44084))

    def test_recurrent(self):
        launches, alarms = replay(("01", ""), "1", 6)
        self.assertEqual([(a.tick, a.tape) for a in launches[:4]],
                         [(0, "1"), (84, "01"), (108, "1"), (444, "01")])
        self.assertEqual(alarms, (None, None))
        self.assertEqual(replay(("01", ""), "0")[1], (44083, 44084))

    def test_literals(self):
        for p in (("",), ("1",), ("00", ""), ("01", "")):
            x, y = encode(p, "0"), encode(p, "1")
            n = 1+space(p, p, 1)
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual([21+i for i, pair in enumerate(zip(x.data, y.data))
                              if pair[0] != pair[1]], positions(p, n)[:1])
            self.assertEqual(len(x.data), len(y.data))

    def test_small(self):
        for p in (("",), ("1",), ("0",)):
            for w in words(2):
                replay(p, w)
        self.assertEqual(replay(("",), "1"), replay(("",), "1", backend="python"))

    def test_bound_on_replay(self):
        for p in (("0", ""), (), ("a",), ("0101", "")):
            with self.assertRaises(ValueError):
                encode(p, "01")
