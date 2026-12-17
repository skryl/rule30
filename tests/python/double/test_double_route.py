from itertools import product
from unittest import TestCase

from research.double.counter.double_counter import install
from research.double.route.double_route import DETECTOR, PATH, WRITE, alarm_time, first_word, read, source, xor_source
from research.general.orbits.orbits import sample

ORDERS = ((0, 0), (0, 1), (1, 0))
BITS = (0, 1)


class DoubleRouteTest(TestCase):
    def test_detector_and_flip(self):
        # Independently observe the entire approach, wait and terminal clock.
        for (i, j), w, d in product(ORDERS+((1, 2), (2, 1), (1, 1)), BITS, BITS):
            x = install(source(i, j, w, d))
            start = 2048*min(i, j)
            windows = [(t, 0, 65) for t in range(2048*max(i, j)+300)]
            for edited in (False, True):
                change = (start+65, 71) if edited else None
                _, bits = sample(x, windows, "python", flip=change)
                hits = [k for k, word in enumerate(bits) if word == DETECTOR]
                expected = alarm_time(i, j, w, d, flip=edited)
                self.assertEqual(hits, [] if expected is None else [expected])
                if w and not d:
                    self.assertEqual(bool(hits), i < j if edited else j < i)

    def test_signed_schedule(self):
        for (i, j), w, d in product(((-8, -2), (3, 3), (10**45, -2)), BITS, BITS):
            s = source(i, j, w, d)
            self.assertEqual(s.events(), {32*t: (t == i)+2*(t == j) for t in (i, j)})
            self.assertEqual(s.port(), 134540628)
            self.assertEqual((s.mask >> 7 & 1, s.mask >> 9 & 1), (w, 1-d))

    def test_rule30_orbit(self):
        for (i, j), w, d in product(ORDERS+((1, 2), (2, 1), (1, 1)), BITS, BITS):
            s = source(i, j, w, d)
            q = int(i == j)
            t = 2048*min(i, j)
            expected = (1-q, 1-d, 1-w, 1-q, d ^ (w & q), q, w, d,
                        (1-(w | d)) if q else d, 1-d, w, w & (d ^ q))
            # Independently run an ordinary full Rule 30 cone from the launch.
            _, bits = sample(install(s), [(t+k, x, 1) for k, x in PATH], "python")
            self.assertEqual(tuple(map(int, bits)), expected)
            self.assertEqual(read(first_word(s), PATH), expected)
            a = s.at(32*min(i, j)+2)
            self.assertEqual(a.c-a.advance().c, 1-w)

    def test_forced_comparison(self):
        for (i, j), w, d in product(ORDERS, BITS, BITS):
            s = source(i, j, w, d)
            x = first_word(s)
            for q, (t, k) in product(BITS, ((1, 9), (64, 72))):
                expected = (d ^ (w & q), q, w, d)
                self.assertEqual(read(x, WRITE, [(t, k, 1-q)]), expected)
                if q != (i == j):
                    _, out = sample(install(s), [(a, b, 1) for a, b in WRITE],
                                    "python", flip=(t, k))
                    self.assertEqual(tuple(map(int, out)), expected)

    def test_forced_debit(self):
        for (i, j), w, d in product(ORDERS, BITS, BITS):
            x = first_word(source(i, j, w, d))
            for v, b in product(BITS, BITS):
                self.assertEqual(read(x, PATH[-3:], [(65, 71, v), (143, 161, 1-b)]),
                                 (1-d, w, v ^ (d & b)))
            # A common intervening edit cannot absorb the leading difference.
            for b in BITS:
                points = [(t, t+6) for t in (192, 193, 256, 4096)]
                a, c = [read(x, points, [(65, 71, v), (143, 161, b)]) for v in BITS]
                self.assertEqual(c, tuple(1-z for z in a))

    def test_xor_branch(self):
        for (i, j), w in product(ORDERS, BITS):
            x = first_word(xor_source(i, j, w))
            self.assertEqual(read(x, [(8, 19), (64, 71), (64, 72), (64, 73), (64, 74)]),
                             (w, w, w ^ (i != j), i <= j, j <= i))
            for r, d in product(BITS, BITS):
                self.assertEqual(read(x, [(8, 19), (64, 72)], [(1, 9, r), (8, 19, d)]),
                                 (w, d ^ r))
