import unittest

from research.queue_dial.click.queue_dial_click import batch, fixture, lag
from research.watch_head_canal.solo.watch_head_canal_solo import walk


class Click(unittest.TestCase):
    def test_table(self):
        found = set()
        for marker in (19, 123):
            for guard in range(16):
                word = marker + (guard << 8)
                for j in range(2):
                    ray = [(walk(word, i) >> j) & 1 for i in range(6)]
                    found.add(lag(ray))
        self.assertEqual(found, {2, 3, 4, 5})

    def test_data(self):
        self.assertEqual(batch(2)[2], 4)

    def test_physical(self):
        values = list(fixture())
        self.assertEqual(len({v[4] for v in values}), 4)
