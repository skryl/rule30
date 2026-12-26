from unittest import TestCase

from research.general.complexity.clock_compact import (
    command, interval, materialize, output, site, substitute,
)
from research.general.complexity.clock_select import board, schedule
from research.general.complexity.succinct import Copies, Join, Lit, decode, encode
from research.general.lamp_stop import carrier29_counter as counter


class CompactTest(TestCase):
    def test_exact_small_row(self):
        w = Join(Lit(""), Copies(10**100, Lit("")))
        b = command(w, 1, 0, 0)
        x = materialize(b)
        y = board("", 0, 1, 1, 0, 1)
        self.assertEqual(x.start, y.start)
        self.assertEqual(x.data, y.data[:len(x.data)])
        for i in range(x.start+len(x.data)-2, x.start+len(x.data)+105):
            self.assertEqual(x[i], y[i])
        self.assertEqual(output(w), list(schedule(0))[-1][:2])

    def test_interior(self):
        w = Copies(2, Join(Lit("10"), Copies(2, Lit("01"))))
        b = command(w, 1, 1, 0)
        self.assertEqual(b.width, 2073+145145*interval(w))
        self.assertEqual(b, decode(encode(b)))
        self.assertLessEqual(len(encode(b)), 62207*(3+len(encode(w))))
        # Check each variable slot and both neighboring slots in physical order.
        for i, d in enumerate("100101"*2):
            for k in (-1, 0, 1):
                j = 6+29*i+k
                slot = counter.slot(int(d) if not k else int(j < 6), (23+5*j) % 29)
                p = -1+145145*interval(w)-715*(j+1)
                self.assertEqual("".join(str(site(b, p+l)) for l in range(715)), slot)
        with self.assertRaises(ValueError):
            materialize(b)

    def test_far(self):
        m = 1 << 120
        w = Join(Copies(m, Lit("00")), Lit("1"))
        b = command(w, 1, 0, 0)
        hi = Copies(m, Copies(m, Lit("0")))
        self.assertEqual(substitute(hi).width, 20735*m*m)
        self.assertLess(len(encode(b)), 110000)
        self.assertGreater(b.width, 1 << 140)
        p = -1+145145*interval(w)-715*(7+58*m)
        for i in range(715):
            self.assertEqual(site(b, p+i), int(counter.slot(1, 24)[i]))
        with self.assertRaises(ValueError):
            command(w, 1, 2, 0)
