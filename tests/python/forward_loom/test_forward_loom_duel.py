import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import raw_origin
from research.forward_loom.duel.forward_loom_duel import reading, replay, schedule
from research.general.sparse_tag.sparse_tag import PROGRAM, source


class DuelTest(unittest.TestCase):
    def test_generated_payload(self):
        period = raw_origin(PROGRAM).period
        for m, n, b in product(range(6), range(6), range(2)):
            s = schedule(m, n, b)
            self.assertEqual(len(s.word), 14*(m+n+4))
            i = len(s.word)+3
            self.assertEqual(s.address, 3*i)
            self.assertEqual(list(PROGRAM.states(s.word, i))[-1], (3, s.payload))
            self.assertEqual(s.payload[0], str(b))
            self.assertEqual(launch(0, s.word)+s.contact//period, launch(3*i, s.payload))
            self.assertLess(s.contact, s.budget)
            self.assertEqual(source(s.word).mark is not None, bool(m != n or b))
            for polarity in range(2):
                j, k = s.arm(m, polarity), s.arm(n, polarity)
                self.assertEqual(j-k, 2*(m-n))
                pin = polarity if b else 1-polarity
                self.assertEqual((1-pin) ^ (j % 2), b)

    def test_first_and_intervention(self):
        for j, k in product(range(5), repeat=2):
            for suffix in ("", "111010"*20):
                first = [replay(j, k, v, suffix)[1] for v in range(2)]
                if j == k:
                    self.assertEqual(first[j % 2], 68+286*j)
                    self.assertIsNone(first[1-j % 2])
                else:
                    self.assertEqual(first, [57+286*min(j, k)]*2)

    def test_one_bit(self):
        for j, k in product(range(3), repeat=2):
            x, y = (reading(j, k, v, "1010")[0] for v in range(2))
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                              if a != b], [36+143*j])

    def test_long_silence(self):
        for j in range(2):
            self.assertIsNone(replay(j, j, 1-j, "10110011"*40, extra=2300)[1])

    def test_invalid(self):
        for data in ((1, -1, 0), (0, 0, 2)):
            with self.assertRaises(ValueError):
                reading(*data)
            with self.assertRaises(ValueError):
                schedule(*data)
        with self.assertRaises(ValueError):
            reading(0, 0, 0, "a")
