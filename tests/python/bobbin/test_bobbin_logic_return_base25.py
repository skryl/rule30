from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_base25 import (
    Base25, DIGITS, ENTRY, EXIT, LINK, MERGED, PACKETS, RESTORE, UNIT, replay, value,
)
from research.bobbin.logic_return.bobbin_logic_return_fold import drive


class TestBase25(unittest.TestCase):
    def test_two_divisions(self):
        self.assertEqual(drive(RESTORE, MERGED), (RESTORE, UNIT))
        for b, s in enumerate(ENTRY):
            self.assertEqual(drive(s, UNIT*DIGITS[b]), (EXIT[b], ''))
            x, y = EXIT[b][:22], EXIT[b][22:]
            t, v = drive(x, UNIT*5)
            self.assertEqual(t, x)
            self.assertEqual(drive(y, v*5), (y, MERGED))
            for n in (0, 1, 3):
                source = UNIT*(25*n+DIGITS[b])
                self.assertEqual(drive(s, source), (EXIT[b], MERGED*n))
                self.assertEqual(drive(s+RESTORE, source), (EXIT[b]+RESTORE, UNIT*n))

    def test_letters(self):
        for b, s in enumerate(EXIT):
            v = s[:6]
            self.assertEqual(drive(v, LINK), (ENTRY[b][1:7], ''))
            for i, table in enumerate(PACKETS):
                for j, w in enumerate(table):
                    self.assertEqual(drive(v, w), (v, str(j) if b == i else ''))

    def test_width(self):
        seen = set()
        for size in range(7):
            for bits in product('01', repeat=size):
                xs = ''.join(bits)
                self.assertNotIn(value(xs), seen)
                seen.add(value(xs))
                self.assertEqual(value(xs+'01'), value(xs)+25**size*value('01'))
        for w in ('', '1', '110', '10'*16):
            a = replay('0'+w, merge_only=True)
            b = replay('1'+w, merge_only=True)
            self.assertEqual((a.copies, a.sweeps), (value(w), 24))
            self.assertEqual((b.copies, b.sweeps), (value(w), 24))

    def test_command(self):
        for xs in ('1', '0', '10110', '00110'):
            result = replay(xs, '011')
            self.assertEqual(result.sweeps, 45)
            self.assertEqual(result.remaining, xs[1:]+('011' if xs[0] == '1' else ''))
            self.assertEqual(result.copies, value(result.remaining))
        with self.assertRaises(ValueError):
            replay('')
        with self.assertRaises(ValueError):
            replay('0', '1', True)
        with self.assertRaises(ValueError):
            Base25().controller((1,))
        with self.assertRaises(ValueError):
            value('2')
