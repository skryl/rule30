"""Separate exact generated tape arithmetic from reduced physical trials."""
from unittest import TestCase

from research.queue_veto.convoy.queue_veto_convoy import HEADER, RATE, commands, source, verify


class Convoy(TestCase):
    def test_equal_width(self):
        self.assertEqual(len(HEADER), 276)
        self.assertEqual(RATE, 1 << 146)
        for n in range(4):
            a, b = source(n, False), source(n, True)
            self.assertEqual(len(a), len(b))
            self.assertEqual([i for i in range(len(a)) if a[i] != b[i]], [5])

    def test_schedule(self):
        for n in range(3):
            pos, neg = commands(n, False), commands(n, True)
            indices = [1298+1152*n+96*j for j in range(n+2)]
            self.assertEqual([i for i, _, _ in pos], indices)
            self.assertEqual([i for i, _, _ in neg], indices)
            self.assertEqual([s for _, s, _ in pos], ["101"]*(n+1)+["100"])
            self.assertEqual([s for _, s, _ in neg], ["001"]*(n+2))
            for seq in (pos, neg):
                self.assertTrue(all(x[2] < y[2] for x, y in zip(seq, seq[1:])))
        self.assertEqual([t.bit_length() for _, _, t in commands(0, False)], [1556, 1804])

    def test_two_calibrated_taps(self):
        for a, dist, anchor, due in (("0", 5, 2298, 10601), ("1", 9, 36642, 11901)):
            for b in ("0", "1"):
                self.assertEqual(verify(a+"0"+b)[1:],
                                 ([0, -1, -dist], anchor, due+4160*int(b)))

    def test_continuation(self):
        self.assertEqual(verify("1000")[1:3], ([0, -1, -9], 36642))
        self.assertEqual(verify("1010")[1:3], ([0, -1, -9], 36642))

    def test_reject(self):
        with self.assertRaises(ValueError):
            commands(-1, False)
        for data in ("", "10", "011"):
            with self.assertRaises(ValueError):
                verify(data)
