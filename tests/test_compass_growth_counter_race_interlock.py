import unittest

from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import labels
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import visit
from research.compass_growth.counter_race_interlock.compass_growth_counter_race_interlock import arm, check, decode, encode, pair
from research.compass_growth.counter_race_store.compass_growth_counter_race_store import encode as original
from research.general.orbits.orbits import sample


class TestInterlock(unittest.TestCase):
    def test_single_window(self):
        for p, q in ((0, 0), (1, 0), (0, 1)):
            y = 13*q+12
            t = visit(p, 2+y)
            a, b = encode(p, p, y), encode(p, p, y+1)
            self.assertEqual((a.start, a.left, a.right, len(a.data)),
                             (b.start, b.left, b.right, len(b.data)))
            lo = -5-t-a.start
            self.assertEqual(a.data[:lo], b.data[:lo])
            self.assertEqual(a.data[lo+11:], b.data[lo+11:])
            self.assertNotEqual(a[5-t], b[5-t])
            windows = [(t-14, -19, 24), (t, 3, 5), (t+1, 6, 1), (t+3, -2, 4)]
            _, v = sample(a, windows, "python")
            _, w = sample(b, windows, "python")
            self.assertEqual([j-19 for j in range(24) if v[0][j] != w[0][j]], [-9])
            self.assertEqual(v[1:], ["11101", "0", "0011"])
            self.assertEqual(w[1][1:], "0001")
            self.assertEqual(w[2], "1")
            self.assertNotEqual(w[3], "0011")

    def test_split(self):
        a, b, c = encode(1, 0, 12), encode(1, 2, 12), encode(1, 2, 13)
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(b.data[-b.start:], c.data[-c.start:])
        self.assertEqual(check(1, 0, 12, a).first, meet(0)+23)
        self.assertEqual(check(1, 2, 12, b).first, meet(1)+34)

    def test_unchanged(self):
        for y in (0, 1, 2, 11, 13, 15, 26):
            self.assertEqual(encode(0, 0, y), original(0, 0, y))

    def test_adjacent_silent(self):
        seen = pair(0, 1)
        self.assertEqual(seen.changes, (-724, -717, -716))
        self.assertEqual(seen.tick, 721)
        self.assertEqual((seen.earlier.first, seen.later.first), (724, None))
        self.assertEqual([v.balance for v in seen.echoes], [2, 1])
        self.assertEqual([v.ray for v in seen.echoes], [302, 445])
        self.assertEqual(seen.earlier.events[-1].next_pc, labels(0)[6])
        self.assertEqual(seen.later.events[len(seen.earlier.events)-1].next_pc, labels(0)[2])
        self.assertTrue(all(v.continuing and not v.after_stop for v in seen.echoes))

    def test_later_alarm(self):
        seen = pair(1, 12)
        self.assertEqual(seen.tick, 2580)
        self.assertEqual((seen.earlier.first, seen.later.first), (2583, 5625))
        self.assertEqual([v.balance for v in seen.echoes], list(range(13, 0, -1)))
        self.assertEqual(seen.echoes[-1].ray, 302+12*143)
        self.assertEqual(seen.earlier.events[-1].delay, 1)
        self.assertEqual(seen.later.events[-1].delay, 12)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            pair(0, -1)
        with self.assertRaises(ValueError):
            encode(0, 0, -1)
        with self.assertRaises(ValueError):
            arm(encode(0, 0, 0), 0, 14)
        with self.assertRaises(ValueError):
            decode(-1, None)
