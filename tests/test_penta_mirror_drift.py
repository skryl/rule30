import unittest
from itertools import product

from research.penta.mirror.penta_mirror import P, replay as reference
from research.penta.mirror_drift.penta_mirror_drift import (
    MASK, PERIOD, WAKE, direct, piece, position, replay, stock, window,
)


class DriftTests(unittest.TestCase):
    def test_all_chunks(self):
        for k, b, t in product(range(2), range(2), range(17)):
            start = 69160-104*k
            end = P+1-2*k
            check = [0, 26, 52, start, start+102, end-72, end-26]
            tags = []
            for j in check:
                n, z, east, r = piece(k, b, t, j)
                self.assertEqual(r, 0)
                full = z | (east << n)
                after = (full ^ ((full >> 1) | (full >> 2))) % (1 << n)
                self.assertEqual(after, piece(k, b, t+1, j)[1])
                tags.extend(j+n-1-i for i in range(n) if (full >> i) & MASK == WAKE)
            self.assertEqual(tags, [26*b] if (t-8-P*k) % 17 == 0 else [])

    def test_layout(self):
        for k in range(-35, 36):
            head = 8+P*k+k % 2
            for j in (0, 1, 25, 26, 51, 52, 69055, 69160, P-73-2*(k % 2),
                      P-72-2*(k % 2), P-25-2*(k % 2), P-2*(k % 2)):
                self.assertEqual(position(head+j), (k, j))
                i = -head-j
                self.assertEqual(stock(i), stock(i+PERIOD))
                w = sum(stock(i+m) << m for m in range(27))
                self.assertEqual(w, window(0, i, ()))

    def test_one_raw_cell(self):
        for k in range(40):
            t = P*k+8
            all_prior = set(range(k))
            self.assertEqual(window(t, -(k % 2), all_prior), WAKE)
            after = all_prior | {k}
            delta = [i for i in range(-90, 10)
                     if (window(t, i, after) ^ window(t, i, all_prior)) & 1]
            self.assertEqual(delta, [-(k % 2)])
            for duration in [1, 444, 34*P, 10**19]:
                x = duration-k % 2
                self.assertTrue((window(t+duration, x, after)
                                 ^ window(t+duration, x, all_prior)) & 1)

    def test_cone(self):
        samples = [(69541, 69533), (69545, -1), (69546, 0),
                   (69561, 15), (69561, 69553)]
        contacts, values = direct("11", 69561, samples)
        self.assertEqual(contacts, [(8, 0, 1), (69545, -1, 1)])
        self.assertEqual(values[69541, 69533], 1)
        for (t, i), bit in values.items():
            self.assertEqual(bit, window(t, i, {0, 1} if t > 69545 else {0}) & 1)

    def test_alarm_line(self):
        bits = "11001"
        contacts, hits = replay(2, 1, bits)
        self.assertEqual(contacts[:len(bits)], [(P*k+8, -(k % 2), int(b))
                                                for k, b in enumerate(bits)])
        self.assertEqual(hits, reference(2, 1, bits))
