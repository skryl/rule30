import itertools
import unittest

from research.general.echo_archive.echo_archive import replay, seed, window

BITS = range(2)


class TestEchoArchive(unittest.TestCase):
    def test_active(self):
        for c, b in itertools.product(BITS, repeat=2):
            for j, event in enumerate(replay(c, b, [], 10), 1):
                d = b ^ (c & j)
                self.assertEqual(event.preload, (1, 1))
                self.assertEqual(event.first, (1-c, c))
                self.assertEqual(event.late, (1-(c & d), d))

    def test_word(self):
        items = ((0, 1), (1, 1), (1, 0), (1, 1))
        for c, b, m in itertools.product(BITS, repeat=3):
            for j, event in enumerate(replay(c, b, items, 11, flip=m), 1):
                d = b ^ 1 ^ m ^ (c & j)
                self.assertEqual(event.late, (1-(c & d), d))

    def test_replacements(self):
        for c, b, l, r in itertools.product(BITS, repeat=4):
            events = list(replay(c, b, [], 9, at=3, mask=(l, r)))
            a, d = events[2].late
            sent = a if c else 1 ^ a ^ d
            p, q = events[3].late
            self.assertEqual(1-p if c else q, sent)
            for e in events[4:]:
                sent ^= c
                self.assertEqual(e.preload, (1, 1))
                self.assertEqual(e.first, (1-c, c))
                self.assertEqual(e.late, (1-(c & sent), sent))

    def test_patch(self):
        for c, b in itertools.product(BITS, repeat=2):
            full = seed(c, b, [])
            short = window(c, b, [], 17)
            self.assertEqual(full.data[-len(short.data):], short.data)
            self.assertEqual(len(full.left), 2661)
