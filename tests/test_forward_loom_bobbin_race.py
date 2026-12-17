import itertools
import unittest

from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, State, count, send
from research.forward_loom_bobbin.race.forward_loom_bobbin_race import (
    FLAG, MARK, TARGET, finish, focus, lift, mute, race, release, replay,
)


def forward(u, n):
    s = State(0, tuple(map(int, u)))
    for _ in range(n):
        s = send(*s)
        if s.write:
            raise AssertionError(('unexpected phase', s.write))
    return ''.join(map(str, s.ones))


class RaceTests(unittest.TestCase):
    def test_fixed_input(self):
        for i in range(5):
            self.assertEqual(count(MARK[str(i)]+'0000'), State(0, (i,)))
        self.assertEqual(forward(lift(3, '01234'), 3), '01234')
        with self.assertRaises(ValueError):
            release(1, 0, 4)

    def test_suspend(self):
        for n in range(4):
            u = lift(n, '333')
            s = State(0, tuple(map(int, lift(1, u))))
            for phase in (2, 0, 3):
                s = send(phase, s.ones)
                self.assertEqual(s.write, phase)
            self.assertEqual(s.ones, tuple(map(int, u)))

    def test_comparisons(self):
        for i, j in itertools.product(range(3), range(2)):
            n = max(2*i+3, 2*j+4)
            actual = forward(race(i, j), n+3)
            self.assertEqual(actual, FLAG if i <= j else '')

    def test_trigger(self):
        for i, j, n in ((0, 0, 4), (0, 0, 5), (1, 0, 5)):
            w = release(i, j, n)
            self.assertEqual(forward(w, n+3), ('12340' if i <= j else '')+TARGET)
        s = send(0, tuple(map(int, '12340'+TARGET)))
        self.assertEqual(s.write, 1)
        self.assertEqual(s.ones[-4:], (2,)*4)

    def test_one_live_high(self):
        pos = focus(True)
        neg = focus(False)
        edited = mute(pos)
        self.assertEqual(len(pos), 50)
        self.assertEqual(len(neg), 20)
        self.assertEqual([i for i in range(len(pos)) if pos[i] != edited[i]], [13])
        self.assertEqual(finish(pos), 239)
        self.assertIsNone(finish(neg))
        self.assertIsNone(finish(edited))
        self.assertEqual(list(literal(edited, 8))[-1][2], State(4, (4,)))
        for w in (pos, neg, edited):
            boundary = {t: v for t, v, _ in literal(w, 10)}
            for t, (_, v) in enumerate(SOURCE.states(w, max(boundary))):
                if t in boundary:
                    self.assertEqual(boundary.pop(t), v)
            self.assertFalse(boundary)
        with self.assertRaises(ValueError):
            mute(neg)

    def test_matching_release(self):
        pos = replay(0, 0, 5)
        neg = replay(1, 0, 5)
        self.assertEqual((pos.stamp, pos.first_empty), (1470835, 1471074))
        self.assertEqual((neg.stamp, neg.first_empty), (1481590, None))
