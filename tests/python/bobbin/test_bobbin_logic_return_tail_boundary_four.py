from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary import (
    Report, run as latched,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_four import (
    commands, run, table, trace, weighted,
)


class FourTest(TestCase):
    def test_first_report(self):
        for n in (*range(1, 56), 125, 250, 625):
            # Independent reference inserts 10+d zeros at the tenth low.
            # Four adds one five-slot block per completed generation.
            # Weighted rotates a five-bit-longer seed and fires on the
            # final low, three command indices before the following high.
            t, p, count = latched(n)
            self.assertEqual(run(n), Report(t+5*count, p, count))
            self.assertEqual(weighted(n), Report(t+5*n-3, (p-2) % 5, count))

    def test_source_tables(self):
        self.assertEqual(len({table(p, b) for p in range(5) for b in (0, 1)}), 4)
        for n in (1, 2, 5, 25):
            clear_blocks = 2
            high = False
            for j, c in enumerate(commands(n)):
                self.assertEqual(c.phase, j % 5)
                self.assertEqual(c.armed, clear_blocks >= 2 and not high)
                high |= bool(c.bit)
                if c.phase == 4:
                    clear_blocks = 0 if high else clear_blocks+1
                    high = False

    def test_meter_raw(self):
        # Supplied bits, no live FIFO connection. Two clean absolute
        # five-bit groups are needed before a second high can trigger.
        bits = '01000'+'00000'*2+'00010'+'00000'+'10000'
        _, z = trace(bits)
        self.assertEqual(len(z), len(bits)+1)
        self.assertEqual([j for j, b in enumerate(bits)
                          if b == z[j] == '1'], [1, 18])

    def test_invalid(self):
        for n in (0, -1):
            with self.assertRaises(ValueError):
                run(n)
            with self.assertRaises(ValueError):
                weighted(n)
        with self.assertRaises(ValueError):
            trace('x')
