"""Exact raw replays for the period-23 records, release and control gates."""

from itertools import product
import unittest

from research.general.orbits.orbits import cone, sample
from research.quad.hidden import quad_hidden as h


class HiddenTapeTests(unittest.TestCase):
    def test_independent_records(self):
        for bits in ('00', '01', '10', '11', '01100110110'):
            x = h.bank(bits)
            windows = [(t, t, h.WIDTH*len(bits)) for t in range(0, 23*20, 23)]
            actual = sample(x, windows)[1]
            for n, word in enumerate(actual):
                expected = ''.join(h.WORDS[int(d) ^ (n % 2)] for d in bits)
                self.assertEqual(word, expected)
                self.assertEqual(word[h.SITE::h.WIDTH], ''.join(str(int(d) ^ (n % 2)) for d in bits))

    def test_closed_and_triggered(self):
        prefix, left = h.preparation()
        self.assertEqual((len(prefix), len(left), int(left, 2)), (1541, 48, 0x64BE00BB7F15))
        early = [(t, t-16, 16) for t in range(h.TICK+1)]
        late = [(h.TICK, h.TICK-3000, 3002), (h.TICK, h.TICK+h.SITE, 1),
                (h.TICK, h.TICK+h.WIDTH, 4*h.WIDTH)]
        common = None
        for d, u, other in product((0, 1), (0, 1), ('0000', '1101')):
            x = h.seed(f'{d}{other}', u)
            y = sample(x, early + late)[1]
            if common is None:
                common = y[:-3]
            self.assertEqual(y[:-3], common)
            self.assertEqual(y[-3], '0'*3000 + f'{u & d}1')
            self.assertEqual(y[-2], str(d))
            self.assertEqual(y[-1], cone(x, h.WIDTH, 5*h.WIDTH))

    def test_other_records_isolated_after_release(self):
        windows = [(t, t-30, h.WIDTH+31) for t in (322, 409, 890, 1023, 1645)]
        a = h.seed('100000', 1)
        b = h.seed('111011', 1)
        self.assertEqual(sample(a, windows)[1], sample(b, windows)[1])
        for x in (a, b):
            high = [(t, t+h.WIDTH+1, 5*h.WIDTH-1) for t in (46, 322, 644, 1840)]
            self.assertEqual(sample(x, high)[1], [cone(x, h.WIDTH+1, 6*h.WIDTH)]*4)

    def test_common_encoding(self):
        for delay in (12, 1024):
            words = [h.program(str(d), u, delay, 1, 0, 1) for d, u in product((0, 1), repeat=2)]
            start = words[0].start
            self.assertEqual(len({cone(x, start, 0) for x in words}), 1)
            raw = h.seed('0', 0)
            for x in words:
                edited = [j for j in range(start-48, 0) if raw[j] != x[j]]
                self.assertTrue(all(-2*delay-2 <= j <= -2*delay for j in edited))

    def test_two_writes(self):
        for delay in (2, 12, 1024):
            for d, u, b, a, c in product((0, 1), repeat=5):
                h.replay(f'{d}101', u, delay, b, a, c)

    def test_small_clock(self):
        self.assertEqual(h.single_table(0, 1), (3, '01'))
        self.assertEqual(h.single_table(0, 2), (4, '0111'))
        for i, k in product((0, 2), range(1, 9)):
            _, table = h.single_table(i, k)
            self.assertEqual(len(table), 1 << k)
            for bit in range(k):
                self.assertTrue(any(table[n] != table[n ^ (1 << bit)] for n in range(len(table))))


if __name__ == '__main__':
    unittest.main()
