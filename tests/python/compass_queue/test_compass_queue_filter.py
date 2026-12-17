from unittest import TestCase

from research.compass_queue.filter.compass_queue_filter import PILOT, REPEAT_ONE, check, examples, live, period_bound, survivors, trace
from research.compass.tally.compass_tally import evolve


class TestQueueFilter(TestCase):
    def test_reachability(self):
        self.assertEqual(live((1, 2, 0, 2, 1, 0)), set())
        self.assertEqual(live((1, 1, 2, 2, 2, 3)), {0, 1, 2})
        self.assertEqual(live((1, 1, 0, 1, 0, 3)), {2})

    def test_short_words(self):
        self.assertEqual(survivors(""), [4096 - 3**6])
        self.assertEqual(survivors("011100"), [3367, 2910, 2232, 1560, 1338, 786, 462])

    def test_reduction(self):
        for x in range(64):
            for t in (0, 1, 3, 11, 50, 193):
                d = period_bound(x, t)
                self.assertGreaterEqual(d, 1)
                self.assertEqual(evolve(x, t), evolve(x, t % d))

    def test_shared_observations(self):
        for example in examples():
            name, bits, counts = check(*example, backend="python")
            self.assertEqual(name, "python")
            self.assertEqual(len(bits), example[-1])
            self.assertGreater(counts[-2], 0)
            self.assertEqual(counts[-1], 0)
            if example[0] == PILOT and example[3] == 0:
                self.assertEqual(bits, "0111001101010110111100000110100")
                self.assertEqual(counts[-2], 6)

    def test_direct(self):
        for tape in ("00", "0001"):
            self.assertEqual(trace(REPEAT_ONE, tape, 0, 26, "python", direct=True)[1],
                             "01110001100110100101111101")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            trace(PILOT, "1", 0, 0)
        with self.assertRaises(ValueError):
            period_bound(-1, 5)
        with self.assertRaises(ValueError):
            survivors("0112")
