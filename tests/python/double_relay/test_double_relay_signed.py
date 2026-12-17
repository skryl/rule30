from itertools import product
from unittest import TestCase

from research.double_relay.signed.double_relay_signed import MOVES, PACKETS, ROUTER, bank, install, replay
from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import DETECTOR


def evolve(raw, ticks):
    for _ in range(ticks):
        raw ^= raw >> 1 | raw >> 2
    return raw


class SignedTest(TestCase):
    def test_digit(self):
        for mode, d, extra in product(range(3), range(2), range(4)):
            x = 182+(d << 9)+(PACKETS[mode] << 10)+(extra << 16)
            self.assertEqual(evolve(x, 4) >> 9 & 1, (d+mode-1) % 2)
            self.assertEqual(evolve(x, 5) & 63, PACKETS[(d+mode-1)//2+1])

    def test_route_words(self):
        for yes, no in product(range(3), repeat=2):
            w = ROUTER[3*yes+no]
            for flip, zero, extra in product(range(2), range(2), range(4)):
                p = PACKETS[1-zero] ^ (flip << 1)
                x = w + (p << 12) + (extra << 18)
                self.assertEqual(evolve(x, 7) & 63, PACKETS[yes if zero ^ flip else no])

    def test_bank(self):
        for a, mode in product(range(16), MOVES):
            for edit in (None, 0, 1, 2, 3):
                s = bank(a, 4, mode, edit=edit, upper=0xabcdef)
                v = a if edit is None else a ^ (1 << edit)
                self.assertEqual(s.opening, v)
                res = v+MOVES.index(mode)-1
                self.assertEqual(s.raw, res % 16)
                self.assertEqual(s.carry, MOVES[1+res//16])
                if res < 16:
                    self.assertEqual(s.natural, max(0, res))
                else:
                    with self.assertRaises(ValueError):
                        _ = s.natural

    def test_long(self):
        self.assertEqual(bank(0, 0, "stay").natural, 0)
        self.assertEqual(bank((1 << 73)-1, 74, "up").natural, 1 << 73)
        self.assertEqual(bank(1 << 74, 75, "down").natural, (1 << 74)-1)

    def test_all_nine_pairs(self):
        for yes, no, a, flip in product(MOVES, MOVES, (0, 5), (False, True)):
            r = replay(a, 0, k=4, l=5, zero=yes, nonzero=no, flip=flip)
            m = yes if (a == 0) ^ flip else no
            self.assertEqual(r.x.natural, max(0, a-1))
            self.assertEqual(r.y.mode, m)
            self.assertEqual(r.y.natural, int(m == "up"))
            self.assertEqual(r.hits, (r.date,) if m == "down" else ())

    def test_direction(self):
        for x in (0, 18):
            r, t = [replay(x, 31, k=5, l=6, flip=f) for f in (False, True)]
            self.assertEqual(r.x, t.x)
            self.assertEqual(r.y.opening, t.y.opening)
            self.assertEqual(r.y.opening, 31)
            self.assertEqual((r.y.natural, t.y.natural), (32, 30) if x == 0 else (30, 32))
            self.assertEqual(r.hits+t.hits, ())

    def test_independent_samples(self):
        k, l = 6, 6
        st = install(0, 0, k=k, l=l)
        self.assertEqual(st, install(0, 0, k=k, l=l, backend="python"))
        for flip in (False, True):
            r = replay(0, 0, k=k, l=l, flip=flip)
            windows = []
            for b, width in ((r.x, k), (r.y, l)):
                for i in range(width):
                    t, j = b.tick+5*i, b.site-5*i
                    windows += [(t, j-1, 1), (t+4, j+3, 1)]
                windows += [(b.tick+5*width, b.site-5*width, 6)]
            windows += [(st.date, -64, 137)]
            _, data = sample(st.row, windows, backend="python",
                             flip=st.decision if flip else None)
            bits = iter(data)
            for b, width in ((r.x, k), (r.y, l)):
                for i in range(width):
                    self.assertEqual(int(next(bits)), b.opening >> i & 1)
                    self.assertEqual(int(next(bits)), b.raw >> i & 1)
                self.assertEqual(int(next(bits)[::-1], 2), PACKETS[MOVES.index(b.carry)])
            self.assertEqual(int(next(bits)[::-1], 2) == DETECTOR, flip)

    def test_errors(self):
        for a, b, k, l in ((4, 0, 2, 2), (0, 7, 4, 3), (1, -1, 4, 3)):
            with self.assertRaises(ValueError):
                install(a, b, k=k, l=l)
        with self.assertRaises(ValueError):
            bank(1, 1, "up", edit=1)
