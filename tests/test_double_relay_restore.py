from itertools import product
from unittest import TestCase

from research.double_relay.restore.double_relay_restore import BORROW, MOVES, bank, install, location, replay
from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import DETECTOR


def evolve(x, ticks):
    for _ in range(ticks):
        x ^= x >> 1 | x >> 2
    return x


class RestoreTest(TestCase):
    def test_cones(self):
        for d, q, extra in product(range(2), range(2), range(16)):
            x = 72079+(d << 17)+(BORROW*q << 18)+(extra << 28)
            self.assertEqual([evolve(x, t) >> 17 & 1 for t in (0, 2, 3, 4, 5)],
                             [d, d ^ q, d, d ^ q, d])
            self.assertEqual(evolve(x, 11) & 1023, BORROW*q*(1-d))
            for t in (2, 3) if q else (2,):
                y = evolve(x, t) ^ (1 << 17)
                self.assertEqual(evolve(y, 4-t) >> 17 & 1, 1 ^ d ^ q)
                self.assertEqual(evolve(y, 5-t) >> 17 & 1, 1 ^ d)
                self.assertEqual(evolve(y, 10-t) & 3, evolve(x, 10) & 3)
                self.assertEqual(evolve(y, 11-t) & 1023, BORROW*q*d)

    def test_bridge(self):
        for q, flip in product(range(2), repeat=2):
            x = 182+((BORROW*q ^ (flip << 3)) << 8)
            self.assertEqual(evolve(x, 5) & 63, 22 if q ^ flip else 12)

    def test_all_edits(self):
        for a in range(32):
            e = bank(a, 5, upper=0xabcdef)
            self.assertEqual(e, (a, (a-1) % 32, a, (a-1) % 32, a, int(not a)))
            for i in range(5):
                for phase in (2, 3) if a % (1 << i) == 0 else (2,):
                    r = bank(a, 5, edit=(i, phase), upper=0xabcdef)
                    value = a ^ (1 << i)
                    self.assertEqual(r.opening, a)
                    self.assertEqual(r.second, (value-1) % 32)
                    self.assertEqual(r.closing, value)
                    self.assertEqual(r.zero, int(not value))

    def test_large(self):
        self.assertEqual(bank(0, 0).zero, 1)
        v = 1 << 81
        self.assertEqual(bank(v, 82).closing, v)
        r = bank(v, 82, edit=(81, 3))
        self.assertEqual((r.closing, r.second, r.zero), (0, (1 << 82)-1, 1))

    def test_signed_arms(self):
        for yes, no, edit in product(MOVES, MOVES, (None, (3, 2), (3, 3))):
            r = replay(0, 0, k=4, l=5, zero=yes, nonzero=no, edit=edit)
            m = no if edit else yes
            self.assertEqual(r.x.closing, 8 if edit else 0)
            self.assertEqual(r.y.mode, m)
            self.assertEqual(r.y.natural, int(m == "up"))
            self.assertEqual(r.hits, (r.date,) if m == "down" else ())

    def test_toward_zero(self):
        for a in (1, 2, 8, 32):
            i = a.bit_length()-1
            for edit in ((i, 2), (i, 3)):
                r = replay(a, 31, k=6, l=6, edit=edit)
                s = replay(a, 31, k=6, l=6, edit=edit, flip=True)
                self.assertEqual((r.x.closing, r.test, r.y.natural), (0, 1, 32))
                self.assertEqual((s.x.closing, s.test, s.y.natural), (0, 0, 30))

    def test_positions(self):
        k, l = 6, 6
        s = install(0, 0, k=k, l=l)
        self.assertEqual(s, install(0, 0, k=k, l=l, backend="python"))
        for edit in (None, (4, 2), (4, 3)):
            r = replay(0, 0, k=k, l=l, edit=edit)
            windows = [(*location(s.site, i, d), 1) for i in range(k)
                       for d in (0, 2, 3, 4, 5)]
            windows.append((*s.decision, 1))
            for i in range(l):
                t, j = r.y.tick+5*i, r.y.site-5*i
                windows += [(t, j-1, 1), (t+4, j+3, 1)]
            windows.append((s.date, -64, 137))
            _, data = sample(s.row, windows, backend="python",
                             flip=location(s.site, *edit) if edit else None)
            bits = iter(data)
            for i in range(k):
                for v in r.x[:-1]:
                    self.assertEqual(int(next(bits)), v >> i & 1)
            self.assertEqual(int(next(bits)), r.test)
            for i in range(l):
                self.assertEqual(int(next(bits)), r.y.opening >> i & 1)
                self.assertEqual(int(next(bits)), r.y.raw >> i & 1)
            self.assertEqual(int(next(bits)[::-1], 2) == DETECTOR, bool(edit))

    def test_errors(self):
        for edit in ((2, 3), (0, 1), (3, 2), 0):
            with self.assertRaises(ValueError):
                bank(1, 3, edit=edit)
        with self.assertRaises(ValueError):
            install(4, 7, k=3, l=3)
