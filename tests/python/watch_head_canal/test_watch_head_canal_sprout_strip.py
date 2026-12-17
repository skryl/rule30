import unittest

from research.compass_queue.overview.compass_queue import launch
from research.watch_head_canal.sprout.watch_head_canal_sprout_strip import PROGRAM, WORDS, commands, replay, upper, walk


class SproutStripTests(unittest.TestCase):
    def test_independent_pins(self):
        for word in WORDS:
            for i, site in enumerate((42, 35, 30)):
                other = word[:i]+str(1-int(word[i]))+word[i+1:]
                self.assertEqual(upper(word) ^ upper(other), 1 << site)
            self.assertEqual(walk(upper(word), 1) >> 45, 0x155)

    def test_physical_launches(self):
        for word in WORDS:
            a, b, c = map(int, word)
            record = commands(word)
            self.assertEqual([x[2] for x in record[:3]], [42, 35, 30])
            self.assertEqual([x[3] for x in record[:3]], [a, b, c])
            if b:
                self.assertEqual(record[1:], ((6-4*a, "10", 35, 1), (6166-4*a, "01", 30, 0),
                                               (6550-4*a, "1", 20, 1)))
                self.assertEqual(walk(upper(word), 6166-4*a) >> 20 & 1, 1)
            else:
                self.assertEqual(len(record), 3)
                self.assertEqual(record[-1], (54-4*a, str(c), 30, c))
        with self.assertRaises(ValueError):
            commands("111")

    def test_growth(self):
        for a in (0, 1):
            word = f"{a}01"
            states = list(PROGRAM.states(word, 43))
            for m in range(11):
                self.assertEqual(states[3+4*m], (3, "0101"*(m+2)))
            self.assertEqual(2*(launch(9, states[3][1])-launch(0, word)), 14180208822-4*a)

    def test_ordinary(self):
        self.assertEqual([replay(word)[3] for word in WORDS],
                         [None, None, 3411939, None, None, 3411718])

    def test_colliding_samples(self):
        levels = [tuple(walk(upper(word), t) >> 20 & 1 for t in (6546, 6550)) for word in WORDS]
        self.assertEqual(levels, [(1, 0), (0, 0), (0, 1), (0, 1), (1, 1), (1, 0)])

    def test_edits(self):
        for word in ("010", "110"):
            for test, bit in (("birth", 1), ("write", 1), ("skip", 0), ("mark", 1)):
                samples, _, _, report = replay(word, test)
                self.assertEqual(samples, (bit,))
                self.assertIsNone(report)
                if test != "mark":
                    samples, _, _, report = replay(word, test+"+mark")
                    self.assertEqual(samples, (bit, 0))
                    self.assertIsNone(report)
            self.assertEqual(replay(word, "cross", 7), ((0,), 1, 144, 3411718+903))
