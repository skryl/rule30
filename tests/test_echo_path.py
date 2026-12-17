import itertools
import unittest

from research.general.echo_path.echo_path import UNIT, replay, seed, window

PAIRS = tuple(itertools.product(range(2), repeat=2))


class TestEchoPath(unittest.TestCase):
    def test_routes(self):
        for s, a, b, flip in itertools.product(PAIRS, PAIRS, PAIRS, range(2)):
            p = a, b
            e, = replay(s, (p,), [0] if flip else [])
            q = 1 ^ (s[0] & s[1]) ^ flip
            self.assertEqual(e.first, (1-s[0], s[0]))
            self.assertEqual(e.late, (q, s[1]))
            self.assertEqual(e.sender, (1, q))
            self.assertEqual(e.preload, (1, 1))
            self.assertEqual(e.destination, (1-p[q][0], p[q][0]))
            self.assertEqual(e.following, p[q])

    def test_cycle(self):
        for s in ((0, 0), (1, 1)):
            events = list(replay(s, UNIT*2))
            self.assertEqual(events[-1].following, s)
            self.assertEqual(set(e.inputs for e in events[:8]), set(PAIRS))
            self.assertEqual([e.inputs for e in events[:8]], [e.inputs for e in events[8:]])

    def test_single_edit(self):
        normal = list(replay((0, 0), UNIT*2))
        for k in (0, 1, 4, 7):
            other = list(replay((0, 0), UNIT*2, [k]))
            self.assertEqual(normal[:k], other[:k])
            for e, f in zip(normal[k:], other[k:]):
                self.assertNotEqual(e.late[0], f.late[0])
                self.assertNotEqual(e.following, f.following)

    def test_prefix(self):
        short = window((1, 0), UNIT[:3])
        full = window((1, 0), UNIT*2)
        self.assertEqual(full.data[-len(short.data):], short.data)
        patch = seed((1, 0), UNIT[:3])
        self.assertEqual(patch.data[-len(short.data):], short.data)
        self.assertEqual(len(patch.left), 2661)
