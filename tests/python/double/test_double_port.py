from itertools import product
from unittest import TestCase

from research.double.port.double_port import (BASE, _calibration, _pairs, b_delay, c_delay, code,
                         debit, delay, pair_time, read_a, sweep, wide_code, window)
from research.general.rule30.rule30 import Row


class DoublePortTest(TestCase):
    def test_generate_default(self):
        # Generate A and B on the upper 27 rays from one orbit. Invert
        # only the low physical bit to obtain the desired C at tick 27.
        for a, p, q in product(range(16), range(2), range(2)):
            high = sweep(0x40271be, 64*((-a) % 32)) ^ (a & 1) ^ p
            x = (high << 1) | (q ^ (sweep(high << 1, 27) & 1))
            self.assertEqual(code(a, p, q), x)
            self.assertEqual(sweep(x, 2048), x)
            y = sweep(x, 1968-27)
            for d in reversed(range(28)):
                self.assertNotEqual((y >> d) & 511, 167)
                y = sweep(y, 1)

    def test_all_masks(self):
        # Compare the prefix-popcount formula with the recurrence and
        # its wrap condition. The C++ replay checks every physical state.
        for mask in range(65536):
            diff = mask ^ BASE
            t = diff.bit_count() & 1
            f = 0
            for a in range(16):
                if a:
                    f ^= t ^ ((diff >> a) & 1)
                if _calibration(a, mask) != (f, t):
                    self.fail((a, mask, f, t))
            self.assertEqual(f, diff & 1)

    def test_raw_control(self):
        for mask in (BASE, 0, 1, 0xffff, 0x5555, 0x0fff, 0x8003):
            single = []
            for a in range(16):
                d = delay(a, mask)
                self.assertIn(d, range(9))
                if code(a, 0, 0, mask) ^ code(a, 1, 0, mask) == 2:
                    single.append(a)
                for b, c in product((-10, 3), (-7, 12)):
                    x = code(a, b, c, mask)
                    self.assertEqual(read_a(x), a)
                    self.assertEqual((x >> 1) & 1, b % 2)
                    self.assertEqual(sweep(x, d) & 1, c % 2)
                    self.assertEqual((sweep(x, 19) >> 4) & 1, (a >> 2) & 1)
                    self.assertEqual((sweep(x, 10) >> 2) & 1, a >> 3)
                    y = sweep(x, 63)
                    self.assertEqual((y >> 1) & 1, b % 2)
                    self.assertEqual(bool(y & 12), a != 0)
                    cost = (b % 2) ^ ((mask >> a) & 1)
                    self.assertEqual(debit(a, b, mask), cost)
                    self.assertEqual(sweep(y, 1),
                                     code((a-1) % 16, b-(a != 0), c-cost, mask))
            self.assertEqual(len(single), 8)
            if mask == BASE:
                self.assertEqual(single, [0, 2, 3, 4, 6, 7, 9, 13])

    def test_ordinary_cones(self):
        # An unrelated left half does not affect the right-moving port.
        for a, mask in product((0, 3, 8, 15), (BASE, 0x40)):
            b, c = -3, -7
            x = code(a, b, c, mask)
            row = Row(f"{x:028b}"[::-1], left="0010110")
            cone = list(row.cone(0, 91, 64))
            d = delay(a, mask)
            self.assertEqual(cone[d][d], c % 2)
            y = sum(v << i for i, v in enumerate(cone[64][64:]))
            self.assertEqual(y, code((a-1) % 16, b-(a != 0), c-debit(a, b, mask), mask))

    def test_high_input(self):
        for q in range(2):
            x, y = code(0, 0, q), code(8, 0, q)
            self.assertEqual(x ^ y, 4)
            self.assertEqual((sweep(x, 27) ^ sweep(y, 27)) & 1, 0)
            self.assertEqual((sweep(x, 64) ^ sweep(y, 64)) & 2, 2)
            self.assertEqual((sweep(x, 91) ^ sweep(y, 91)) & 1, 1)

    def test_single_write_in_every_phase(self):
        # Varying the lowest two table bits realizes every calibration
        # at each nonzero phase, and both possible twists at zero.
        for a, k, p, q in product(range(16), range(4), range(2), range(2)):
            mask = BASE ^ k
            x = code(a, p, q, mask)
            other = code(a, 1-p, q, mask)
            w = window(a, mask)
            self.assertIn(w, range(27))
            self.assertEqual(sweep(x, w) & 3, 2*p + q)
            for d in (delay(a, mask), w, pair_time(a, mask)):
                y = sweep(x, d) ^ 2
                self.assertEqual(y, sweep(other, d))
                z = sweep(y, 64-d)
                self.assertEqual(z, code((a-1) % 16, 1-p-(a != 0),
                                         q-debit(a, 1-p, mask), mask))
            early, late = sweep(x, 21), sweep(x, 23)
            self.assertTrue(early & 8)
            same = (early >> 1) & 1 == (early >> 2) & 1
            self.assertEqual((early ^ late) & 1, same)
            self.assertIn(pair_time(a, mask), (21, 23))
        self.assertEqual(window(7, 0x64e7), 26)

    def test_wide_orbits(self):
        # Four seeds generate the entire 256-state port. Start at A=B=0,
        # with the two unmodified C digits on the two extra rays.
        for initial_c in range(4):
            a, b, c = 0, 0, initial_c
            x = 4*code(0, 0, c) + 2*(c & 1) + c//2
            seed = x
            for _ in range(64):
                self.assertEqual(wide_code(a, b, c), x)
                x = sweep(x, 64)
                a, b, c = (a-1) % 16, b-(a != 0), c-debit(a, b)
            self.assertEqual(x, seed)
            self.assertEqual((b, c), (-60, initial_c-32))

    def test_second_digits(self):
        for a, b, c in product(range(16), range(-2, 2), range(-3, 1)):
            for mask in (BASE, 0x8000, 1, 0, 0x1234, 0xffff):
                x = wide_code(a, b, c, mask)
                self.assertEqual(x >> 2, code(a, b, c, mask))
                t, u = c_delay(a, mask)
                self.assertLessEqual(max(t, u), 39)
                self.assertLessEqual(b_delay(a), 46)
                self.assertEqual((sweep(x, b_delay(a)) >> 1) & 1, (b >> 1) & 1)
                self.assertEqual((sweep(x, t) ^ (sweep(x, u) >> 1)) & 1, (c >> 1) & 1)
                self.assertEqual(sweep(x, 64), wide_code((a-1) % 16, b-(a != 0),
                                                        c-debit(a, b, mask), mask))

    def test_pair_generation(self):
        # Generate every delay pair used in DoublePortWideRead.lean.
        latest = 0
        for a, i, j in product(range(16), range(4), range(4)):
            key = sum((((c-(j if b % 2 else i)) >> 1) & 1) << (2*b+c)
                      for b, c in product(range(4), range(2)))
            t, u = _pairs(a)[key]
            latest = max(latest, t, u)
            for b, c in product(range(4), repeat=2):
                x = wide_code(a, b, c)
                self.assertEqual((sweep(x, t) ^ (sweep(x, u) >> 1)) & 1,
                                 ((c-(j if b % 2 else i)) >> 1) & 1)
        self.assertEqual(latest, 39)

    def test_boundaries(self):
        for a, mask in ((16, BASE), (-1, BASE), (0, -1), (1, 65536)):
            with self.assertRaises(ValueError):
                code(a, 0, 0, mask)
            with self.assertRaises(ValueError):
                delay(a, mask)
            with self.assertRaises(ValueError):
                debit(a, 1, mask)
        with self.assertRaises(ValueError):
            sweep(1, -1)
