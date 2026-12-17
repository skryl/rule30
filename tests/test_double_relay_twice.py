from itertools import product
from unittest import TestCase

from research.double_relay.twice.double_relay_twice import FLAGS, HEAD, PACKETS, bank, install, replay
from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import DETECTOR


class TwiceTest(TestCase):
    def test_truth_table(self):
        for d, q, c, edit in product(range(2), repeat=4):
            for upper in (0, 826519, 0xffff):
                b = bank(d, 1, q, c, edit=0 if edit else None, upper=upper)
                u = d ^ q ^ edit
                self.assertEqual(b, (0, 0, (q, c), d, d ^ q, u, u ^ c, (q*(1-d), c*(1-u))))
                raw = HEAD[d] + (PACKETS[FLAGS[2*q+c]] << 19) + (upper << 27)
                for _ in range(3):
                    raw ^= raw >> 1 | raw >> 2
                self.assertEqual(raw >> 18 & 7, (d ^ q)+4*c)

    def test_all_three_bit_operands(self):
        for a, q, c in product(range(8), range(2), range(2)):
            first = (a-q) % 8
            for edit in (None, 0, 1, 2):
                b = bank(a, 3, q, c, edit=edit)
                stored = first if edit is None else first ^ (1 << edit)
                self.assertEqual(b.first, first)
                self.assertEqual(b.stored, stored)
                self.assertEqual(b.second, (stored-c) % 8)
                self.assertEqual(b.terminal, (int(q > a), int(c > stored)))
                if edit is None:
                    self.assertEqual(b.natural, max(0, a-q-c))

    def test_long_carry(self):
        self.assertEqual(bank(0, 0).terminal, (1, 1))
        r = bank(1+(1 << 64), 65)
        self.assertEqual((r.first, r.second), (1 << 64, (1 << 64)-1))
        self.assertEqual(bank(1, 65, edit=64).second, (1 << 64)-1)

    def test_authorized_debits_and_station(self):
        for a, b in product((0, 1, 2, 19), (0, 1, 9)):
            s = replay(a, b, k=5, l=4)
            self.assertEqual(s.x.natural, max(0, a-2))
            self.assertEqual(s.x.terminal, (int(a == 0), int(a == 1)))
            self.assertEqual(s.y.requests, (int(a > 0), int(a > 1)))
            self.assertEqual(s.y.natural, max(0, b-min(a, 2)))
            self.assertEqual(s.hits, (s.date,) if b < min(a, 2) else ())
            self.assertEqual(s.y.tick, 156*5+130)
            self.assertEqual(s.y.site, s.x.site-72*5-60)

    def test_credit(self):
        a, b = 10, 31
        r = replay(a, 255-b, k=4, l=8)
        self.assertEqual(255-r.y.second, b+2)
        self.assertEqual(r.hits, ())

    def test_every_intermediate_digit(self):
        before = replay(1, 1, k=5, l=4)
        self.assertEqual(before.hits, ())
        for i in range(5):
            after = replay(1, 1, k=5, l=4, edit=i)
            self.assertEqual(after.x.first, 0)
            self.assertEqual(after.x.stored, 1 << i)
            self.assertEqual(after.x.second, (1 << i)-1)
            self.assertEqual(after.x.terminal, (0, 0))
            self.assertEqual(after.y.opening, before.y.opening)
            self.assertEqual(after.y.terminal, (0, 1))
            self.assertEqual(after.hits, (before.date,))

    def test_absolute_sites(self):
        k, l = 3, 2
        row, site, date = install(1, 1, k=k, l=l, backend="python")
        self.assertEqual((row, site, date), install(1, 1, k=k, l=l))
        for edit in (None, 0, 2):
            r = replay(1, 1, k=k, l=l, edit=edit)
            flip = None if edit is None else (156*edit+3, site-72*edit+2)
            windows = []
            for item, n in ((r.x, k), (r.y, l)):
                for i in range(n):
                    t, j = item.tick+156*i, item.site-72*i
                    windows += [(t, j-1, 1), (t+3, j+2, 1), (t+4, j+3, 1)]
                windows += [(item.tick+156*n, item.site-72*n, 8)]
            windows += [(date, -64, 137)]
            _, data = sample(row, windows, flip=flip, backend="python")
            stream = iter(data)
            for item, n in ((r.x, k), (r.y, l)):
                for i in range(n):
                    for v in (item.opening, item.first, item.second):
                        self.assertEqual(int(next(stream)), v >> i & 1)
                q, c = item.terminal
                self.assertEqual(int(next(stream)[::-1], 2), PACKETS[FLAGS[2*q+c]])
            self.assertEqual(int(next(stream)[::-1], 2) == DETECTOR, edit is not None)

    def test_errors(self):
        for a, k in ((8, 3), (1, -2), (-1, 1)):
            with self.assertRaises(ValueError):
                bank(a, k)
        with self.assertRaises(ValueError):
            bank(1, 1, edit=1)
        with self.assertRaises(ValueError):
            bank(1, 3, c=3)
        with self.assertRaises(ValueError):
            install(0, 1, k=0)
