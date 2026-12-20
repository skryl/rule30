"""Both branches of one physical five-rule selector, including fresh address returns."""

import itertools
import unittest

from research.bobbin.relay.bobbin_relay_pages import (
    EXE, INVERSE_EXE, encoder, replay, schedule, selected_source, tables, touch,
)


class Compiler(unittest.TestCase):
    def test_lengths(self):
        for n in (0, 1, 3, 128):
            self.assertEqual(len(tables("10"+"0"*n, "01"+"1"*n)), 4*n+4)
            self.assertEqual(touch(n), (204061+278148*n, 4653))
            times = [t for t, _ in schedule(n)]
            self.assertEqual(len(times), 3*n+2)
            self.assertEqual(times, sorted(set(times)))
        with self.assertRaises(ValueError):
            tables("0", "1")
        with self.assertRaises(ValueError):
            tables("00", "100")
        with self.assertRaises(ValueError):
            tables("011", "00?")

    def test_one_pair_of_literals_per_table(self):
        a = tables("0000", "0000")
        for j, position in enumerate((0, 1, 3, 7)):
            for r in (0, 1):
                inputs = ["0000", "0000"]
                inputs[r] = "0"*j+"1"+"0"*(3-j)
                b = tables(*inputs)
                self.assertEqual([k for k, (x, y) in enumerate(zip(a, b)) if x != y], [position])

    def test_all_three_bit_pages(self):
        pages = ["".join(a) for a in itertools.product("01", repeat=3)]
        for x, y in itertools.product(pages, repeat=2):
            fs = tables(x, y)
            for r, operand in enumerate((x, y)):
                value = 3-r
                states = []
                for f in fs:
                    value = f[value]
                    states.append(value)
                expected = operand[:2] == "11" or operand[2] == "1"
                self.assertEqual(4 in states, expected)
                self.assertEqual(states[-1] == 4, expected)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_conjunction_inhibits_the_alarm(self):
        x, y = "11", "10"
        a = encoder("11", x, y)
        b = encoder("01", x, y)
        self.assertEqual(int(a.data, 2) ^ int(b.data, 2), 1 << 11)
        neg = replay("11", x, y, scan=True)
        pos = replay("01", x, y, scan=True)
        rev = replay("11", x, y, flip_head=True)
        self.assertEqual(neg.vertical, ())
        self.assertEqual(pos.vertical, (215101, 284638))
        self.assertEqual(pos.reports, rev.reports)
        self.assertIsNone(selected_source(x, y, neg))
        self.assertEqual(selected_source(x, y, pos), 76194234987345)

    def test_address_overrides_both_directions(self):
        x, y = "000", "001"
        a = replay("11", x, y, scan=True)
        b = replay("11", x, y, flip=0, scan=True)
        c = replay("01", x, y, flip=0, scan=True)
        self.assertEqual(a.pins, (0, None))
        self.assertEqual(b.pins, (0, 1))
        self.assertEqual(c.pins, (1, None))
        self.assertEqual(a.vertical, (423712, 562786))
        self.assertEqual(b.vertical, ())
        self.assertEqual(c.vertical, a.vertical)
        self.assertEqual(a.gates, "10101")
        self.assertEqual(b.gates, "11010")
        self.assertEqual(selected_source(x, y, a), 2608509875908748929097035)
        with self.assertRaises(ValueError):
            selected_source(x, y, c)


if __name__ == "__main__":
    unittest.main()
