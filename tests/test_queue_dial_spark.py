import unittest

from research.queue_dial.spark.queue_dial_spark import batch, fixture, tune
from research.watch_head_canal.solo.watch_head_canal_solo import walk


class Spark(unittest.TestCase):
    def test_tuner(self):
        seen = set()
        for rank in range(3, 7):
            for suffix in range(1, (128 if rank == 3 else 32), 2):
                branch, rail = tune(rank, suffix)
                seen.add(branch)
                half = 1 << (rank+suffix.bit_length()-1)
                for m in range(3):
                    for t in range((rank-3)//2+1):
                        self.assertEqual(walk(rail, half*m+t) & 1, (t+m) % 2)
        self.assertEqual(seen, {1, 2, 3, 4})

    def test_data(self):
        self.assertEqual(batch(4), (9584, 2544, 13, 695089))

    def test_physical(self):
        values = list(fixture())
        self.assertEqual([x[3] for x in values], [384, 385, 386])
