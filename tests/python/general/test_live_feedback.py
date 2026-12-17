import itertools
import unittest

from research.general.live_feedback.live_feedback import ACTIONS, GATE, PROGRAMS, replay, seed, window


class TestLiveFeedback(unittest.TestCase):
    def test_compiler(self):
        self.assertEqual(len(PROGRAMS), 256)
        for dst, word in PROGRAMS.items():
            self.assertEqual(len(word), 13)
            state = (0, 1, 2, 3)
            for op in word:
                state = tuple(ACTIONS[op][i] for i in state)
            self.assertEqual(state, dst)

    def test_writes(self):
        for n, op, edit in itertools.product(range(4), ACTIONS, range(2)):
            s = divmod(n, 2)
            e, = replay(s, op, [0] if edit else [])
            self.assertEqual(e.early, (1-s[0], s[0]))
            self.assertEqual(e.chosen, 0 if s[0] else 4)
            self.assertEqual(e.late[e.chosen//4], s[0] ^ s[1] ^ edit)
            self.assertEqual(e.preload, (1, 1))
            self.assertEqual(e.following, divmod(ACTIONS[op][n ^ edit], 2))

    def test_two_reads(self):
        for n, setting in itertools.product(range(4), repeat=2):
            s = divmod(n, 2)
            events = list(replay(s, PROGRAMS[GATE], [i for i in range(2) if setting >> i & 1]))
            c, b = divmod(n ^ setting, 2)
            self.assertEqual(events[1].chosen, 0 if b else 4)
            self.assertEqual(events[1].following, (c, b))
            self.assertEqual(events[-1].following, (1 ^ (c & b), c ^ b))

    def test_later_rounds(self):
        word = PROGRAMS[GATE]*3
        for start in ((0, 0), (1, 1)):
            baseline = list(replay(start, word))
            self.assertEqual(baseline[-1].following, start)
            for j in (0, 1, 13, 14):
                other = list(replay(start, word, [j]))
                self.assertEqual(baseline[:j], other[:j])
                for k in range(j//13, 3):
                    end = 13*k+12
                    self.assertNotEqual(baseline[end].following, other[end].following)

    def test_restriction(self):
        short = window((1, 0), "SL")
        long = window((1, 0), PROGRAMS[GATE][1:])
        full = seed((1, 0), "SL")
        self.assertEqual(short.data, long.data[-len(short.data):])
        self.assertEqual(short.data, full.data[-len(short.data):])
        self.assertEqual(len(full.left), 2661)
