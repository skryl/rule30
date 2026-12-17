import unittest

from research.two.five_rate.two_five_rate import KEYS, SYMBOL, State, decode, replay, seed, tape, verify
from research.two.five_maps.two_five_maps import codes


class RateTest(unittest.TestCase):
    def test_all_views_and_both_arms(self):
        for x, y in ((0, 0), (0, 4), (3, 0), (3, 1), (1, 5), (4, 2), (5, 7)):
            with self.subTest(x=x, y=y):
                row = seed(x, y)
                ordinary = replay(row)
                changed = replay(row, True)
                verify(ordinary, x, y)
                verify(changed, x, y, True)
                self.assertEqual(bool(ordinary.hits), y % 2 == 1 if y else x % 2 == 0)
                self.assertEqual(ordinary.hits != changed.hits, x % 2 == 1)
                self.assertEqual(ordinary.first, changed.first)
                self.assertEqual(ordinary.date, changed.date)
                for seen in (ordinary, changed):
                    self.assertEqual("".join(h.word for h in seen.headers), tape(x, y))
                    for n, visit in enumerate(seen.launches):
                        self.assertEqual(decode(seen.headers[n:]), visit.state)

    def test_one_bit_and_arbitrarily_large_credit_difference(self):
        for x, y in ((4, 0), (7, 1), (5, 3)):
            row = seed(x, y)
            ordinary, changed = replay(row), replay(row, True)
            for i in range(x+1):
                a, b = ordinary.launches[i], changed.launches[i]
                self.assertEqual((a.state.x, b.state.x), (x-i, x-i))
                self.assertEqual(abs(a.state.y-b.state.y), i)
            r = max(0, y-1)
            common = x+1+x+r
            for i in range(x+1):
                a, b = ordinary.headers[common+i], changed.headers[common+i]
                self.assertEqual((a.tick, a.site, a.word), (b.tick, b.site, b.word))
                self.assertEqual(a.zero != b.zero, i < x)
            self.assertEqual(abs(ordinary.launches[-1].tick-changed.launches[-1].tick), 52*x)

    def test_same_script_different_control(self):
        for x in (0, 1, 3):
            a = seed(x, 0)
            b = seed(x, 1)
            self.assertEqual(a.start, b.start)
            self.assertEqual(len(a.data), len(b.data))
            diff = [a.start+i for i, (v, w) in enumerate(zip(a.data, b.data)) if v != w]
            self.assertEqual(diff, [6*((len(a.data)-8)//72)-1])
            u, v = replay(a, True), replay(b)
            self.assertEqual(u.launches, v.launches)
            self.assertEqual(u.hits, v.hits)

    def test_causal_sample_times(self):
        ordinary = replay(seed(3, 1))
        self.assertEqual(ordinary.launches[0].state, State("fast", 3, 0))
        self.assertEqual(ordinary.launches[4].state, State("even", 0, 6))
        self.assertEqual((ordinary.launches[7].tick+5, ordinary.launches[7].site), (408, 2195))
        self.assertEqual(ordinary.hits, (5165,))
        self.assertEqual(replay(seed(3, 1), True).hits, ())

    def test_three_adjacent_bits(self):
        self.assertEqual(len(set(SYMBOL.values())), 6)
        for letter, script in KEYS.items():
            q = next(codes(script))
            self.assertEqual(SYMBOL[q >> 6 & 7], letter)
        with self.assertRaises(ValueError):
            seed(-1, 4)
