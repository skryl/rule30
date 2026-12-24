"""Check the two delayed physical triples at each pass and the final mask."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_wake as wake


class StripCompareOrderWakeTest(TestCase):
    def test_scalar(self):
        _, _, _, trace = wake.record((), 1, 20, 96, "python")
        _, _, _, fast = wake.record((), 1, 20, 96)
        self.assertEqual(trace, fast)
        self.assertTrue(wake.scan(trace, 2))

    def test_delays(self):
        for a, b in ((3, 1), (1, 3)):
            cs = wake.order.compare(a, b), wake.order.write(2, 1, 0)
            _, n, r, trace = wake.record(cs, 0, 240, 512)
            self.assertEqual((n, r), (176, 6))
            self.assertEqual(trace[0][wake.WEST+1], str(int(a <= b)))
            for lag, depth in ((2, 15), (4, 100), (8, 145), (16, 200)):
                events = wake.repeated(trace, [lag])
                self.assertTrue(any(j > depth and b >= 2 for p, phase, j, b in events))
                for p, phase, j, b in events:
                    self.assertLess(phase, 5)
                    self.assertLessEqual(b, 5*j+4)

    def test_no_inferred_match_beyond_the_window(self):
        _, _, _, short = wake.record((), 0, 30, 2)
        self.assertFalse(wake.scan(short, 2))
        with self.assertRaises(ValueError):
            wake.scan(short, 0)
