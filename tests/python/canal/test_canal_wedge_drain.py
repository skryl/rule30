import unittest

from research.canal.wedge.canal_wedge import IDLE, replay
from research.canal.wedge_drain.canal_wedge_drain import labels, source, trace


class DrainTests(unittest.TestCase):
    def test_complete_pass(self):
        for n in (0, 1, 2, 3, 15, 64, 257):
            words = set()
            for tag in labels():
                gen, word, step, period = trace(n, tag)
                a, b, c, d = map(int, tag)
                self.assertEqual(len(source(n, tag)), 35+4*n)
                self.assertEqual(gen[:14], f"{a}00{b}0{b}{1-b}0{c}{1-c}0{1-d}00")
                self.assertEqual(word, f"{1-d}{1-c}{1-b}{a}")
                self.assertEqual(period, 2 if tag == "1111" else 0)
                self.assertGreater(step, len(source(n, tag)))
                self.assertEqual(word == IDLE, period == 2)
                words.add(word)
            self.assertEqual(len(words), 16)

    def test_contact(self):
        for tag in labels():
            _, word, _, period = trace(5, tag)
            self.assertEqual(replay(word, links=2)[1], None if period else 343)

    def test_invalid(self):
        for n, tag in ((-1, "1111"), (0, "1"), (3, "100x")):
            with self.assertRaises(ValueError):
                source(n, tag)
