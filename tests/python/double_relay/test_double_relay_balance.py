from itertools import product
from unittest import TestCase

from research.double_relay.balance.double_relay_balance import (
    ALARM, BASE, SITE, UPPER, _western, delay, location, release, replay, seed, tap,
)
from research.double_relay.contact.double_relay_contact import SHARD
from research.double_relay.orbit.double_relay_orbit import _advance
from research.general.orbits.orbits import first, sample


class BalanceTest(TestCase):
    def test_encoder_and_inverse(self):
        self.assertEqual(BASE >> 35, UPPER)
        for x, y in ((0, 0), (2, 1), (3, 3), (1, 4)):
            row = seed(x, y)
            self.assertEqual(len(row.data), 103+1024*x+1536*y)
            self.assertEqual(row.start, -35-512*x-1536*y)
            self.assertEqual((row.left, row.right), ("10", "0"))
            self.assertEqual(int(row.data[-48:][::-1], 2), SHARD)
            self.assertIn(int(row.data[:10][::-1], 2), (0xF1, 0x171))
            self.assertEqual(row[row.start], 1)
            self.assertEqual(row[row.start-1], 1)
            width = 35+1536*y+8
            west = _western(y, width)
            self.assertEqual(west[:8], "01"*4)
            z = int(west[::-1], 2) | UPPER << width
            self.assertEqual(_advance(z, 512*y),
                             int(_western(0, width)[::-1], 2) | UPPER << width)

    def test_full_trace(self):
        for x, y in ((0, 0), (0, 3), (3, 0), (1, 2), (3, 3), (4, 2), (2, 5)):
            result = replay(x, y, width=4, quiet=160, backend="python")
            self.assertEqual(result.first, None if x == y else 512*x+delay(abs(x-y)))
            for i in range(min(x, y)+1):
                opening, mid = result.live[2*i:2*i+2]
                self.assertEqual(opening, (512*i, "first", x-i, y-i))
                self.assertEqual(mid, (512*i+2, "second" if x > i else "last",
                                       max(x-i-1, 0), y-i))

    def test_exact_delays(self):
        self.assertEqual(tuple(map(tap, range(10))), (0, 1, 3, 7, 12, 13, 16, 18, 19, 22))
        for x, y, wait in ((1, 0, 13), (0, 2, 14), (0, 4, 16), (8, 0, 20), (1, 7, 14)):
            result = replay(x, y, width=2, backend="python")
            self.assertEqual(result.first, 512*x+wait)

    def test_actual_digits(self):
        # Include signed surplus after source underflow.
        x, y = 5, 2
        row = seed(x, y)
        windows = [(512*i+dt, 512*i+dt-512*x-2, 23)
                   for i in range(x+1) for dt in (0, 2, 34)]
        _, data = sample(row, windows, backend="python")
        for i in range(x+1):
            before, pc, written = data[3*i:3*i+3]
            self.assertEqual(int(before[22]), int(i == x))
            self.assertEqual(int(pc[22]), int(i == x))
            self.assertEqual(int(before[:2], 2), (i-y) % 4)
            self.assertEqual(int(written[:2], 2), (i-y+(i < x)) % 4)
            if i < x:
                self.assertEqual(written[:2], data[3*i+3][:2])
            _, (choice, switched) = sample(row, windows[3*i+1:3*i+3],
                                          flip=(512*i, 512*i-512*x+20), backend="python")
            self.assertNotEqual(choice[22], pc[22])
            self.assertEqual(int(switched[:2], 2), (i-y+(i == x)) % 4)

    def test_release(self):
        for t, i in product((34, 546, 1023), (0, 1, 13)):
            self.assertEqual(release(2, t, i, backend="python"), 1024+13+i)
        self.assertEqual(release(0, 13, 0, backend="python"), 13)
        _, (stripe,) = sample(seed(2, 2), [(1024+13, -200, 217)], backend="python")
        self.assertEqual(stripe, "10"*108+"1")

    def test_defer(self):
        for x, y in ((0, 1), (3, 1), (4, 0)):
            due = 512*x+delay(abs(x-y))
            flip = location(x, 0, due-512*x-13)
            _, hit = first(seed(x, y), ALARM, due, site=SITE, flip=flip, backend="python")
            self.assertIsNone(hit)

    def test_invalid(self):
        for x, y in ((1, -1), (-1, 1), (1, 0.5)):
            with self.assertRaises(ValueError):
                seed(x, y)
        with self.assertRaises(ValueError):
            replay(0, 0, width=0)
        with self.assertRaises(ValueError):
            release(1, 526, 0)
        with self.assertRaises(ValueError):
            delay(0)
