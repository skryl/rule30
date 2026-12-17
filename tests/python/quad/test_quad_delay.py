"""Physical replays of the variable-delay records and clock receiver."""

import random
import unittest

from research.general.orbits.orbits import cone, sample
from research.quad.delay import quad_delay as d
from research.general.rule30.rule30 import Row, words


class DelayTests(unittest.TestCase):
    def test_records(self):
        self.assertEqual(d.MARK, '11101')
        for bit, record in enumerate(d.RECORDS):
            self.assertEqual(len(record), 2524)
            self.assertEqual(int(record[758]), bit)
            x = Row(record*2)
            checks = [(t, t, 2) for t in range(46)] + [(46, 46, 2524)]
            actual = sample(x, checks)[1]
            self.assertEqual(actual[:-1], [d.word(v, 2) for v in d.SIGNAL])
            self.assertEqual(actual[-1], record)

    def test_full_rail_until_arrival(self):
        rng = random.Random(219)
        for bit, record in enumerate(d.RECORDS):
            ticks = d.PERIOD*(41+bit)
            for _ in range(3):
                extra = d.word(rng.getrandbits(2000), 2000)
                x = Row(record + d.MARK + extra)
                checks = [(t, t, 2) for t in range(ticks)] + [(ticks, ticks, 5)]
                actual = sample(x, checks)[1]
                self.assertEqual(actual[:-1], [d.word(d.SIGNAL[t % 46], 2)
                                               for t in range(ticks)])
                self.assertEqual(actual[-1], d.MARK)

    def test_independent_receiver(self):
        for k in range(4):
            low = d.initial('000', k, 0, 277).data[:277]
            for i in range(8):
                bits = f'{i:03b}'
                x = d.initial(bits, k, 0, 277)
                y = d.initial(bits, k, 1, 277)
                self.assertEqual(x.data[:277], low)
                self.assertEqual(x.data[1:], y.data[1:])
                self.assertNotEqual(x[-277], y[-277])
                self.assertEqual((x.left, x.right), ('0', '0'))
                self.assertEqual(''.join(str(x[d.WIDTH*j+758]) for j in range(3)), bits)

    def test_finite_weight_gate(self):
        self.assertEqual([d.address(i) for i in range(6)], [8, 9, 12, 18, 19, 21])
        for bits in [*words(2), '1111', '0000', '10110010']:
            n = len(bits)
            for k in range(n+1):
                width = 92*n+1
                _, ticks, contact = d.replay(bits, k, k % 2, width)
                self.assertEqual(ticks, 1886*n+46*bits.count('1'))
                self.assertEqual(contact == width, k == bits.count('1'))
                if contact != width:
                    self.assertLess(contact, 92*n)
        self.assertEqual(d.replay('1111', 0, 1, 391)[2], 12)
        self.assertEqual(d.replay('0000', 4, 0, 391)[2], 12)

    def test_unbounded_background(self):
        x = d.initial('1', 1)
        self.assertEqual(len(x.left), 48)
        span = -x.start + 200
        self.assertEqual(cone(x, -span, 0), d.prepare(1, 1, span)[0])
        self.assertEqual(d.replay('1', 1)[1:], (1932, None))
        self.assertEqual(d.replay('0', 1)[1:], (1886, 8))

    def test_small_return_and_diagnostic(self):
        # With an empty stack the basic controller period is just 32.
        # The bound for even one full record is far beyond this replay.
        for i, distance in enumerate((9, 10, 12, 16, 17, 19)):
            period = 32 << i
            for b in (0, 1):
                x = d.initial('', 0, b, distance)
                expected = []
                for r in range(4):
                    t = period*r
                    old = b ^ (r % 2)
                    expected.append((t, t-distance, str(old) + '0'*(distance-1) + d.MARK))
                    expected.extend(d.crossing(t, distance, old))
                checks = [(t, j, len(w)) for t, j, w in expected]
                self.assertEqual(sample(x, checks)[1], [w for _, _, w in expected])
                # Separate diagnostic. Flipping the write changes the later read.
                t = (distance+1)//2
                read, j, raw = next(d.crossing(period, distance, 1-b))
                edited = sample(x, [(read, j, 1)], flip=(t, t-distance))[1][0]
                self.assertNotEqual(edited, raw)

    def test_malformed(self):
        for args in [('00', 3, 0, 192), ('1', 1, 2, 92), ('0', 0, 0, 91),
                     ('1', 1, 1, None), ('10x', 0, 0, 345)]:
            with self.assertRaises(ValueError):
                d.initial(*args)
