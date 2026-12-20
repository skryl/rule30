"""Independent input strips, stationary detectors and generated head diagnostics."""

import unittest

from research.bobbin.relay.bobbin_relay import (
    EXE, INVERSE_EXE, STRIDE, edge, install, replay, source,
)


class Layout(unittest.TestCase):
    def test_addresses(self):
        for i in (0, 1, 2, 1 << 60):
            self.assertEqual(edge(i), -61_787-208_611*i)
            self.assertEqual(edge(i)-edge(i+1), STRIDE)
            self.assertLess(edge(i+1), -18_929-(209_576+STRIDE*i))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            install("01?", 1)
        with self.assertRaises(ValueError):
            install("01", 0)
        with self.assertRaises(ValueError):
            edge(-1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_independent_slots(self):
        seeds = [install(bits, 2) for bits in ("00", "01", "10", "11")]
        a, b, c, d = (int(x.data, 2) for x in seeds)
        self.assertEqual(a ^ b, c ^ d)
        self.assertEqual(a ^ c, b ^ d)
        self.assertEqual((a ^ b) & (a ^ c), 0)
        for i in range(2):
            for n in range(4):
                self.assertEqual(seeds[n][edge(i)] ^ seeds[0][edge(i)], (n >> (1-i)) & 1)

    def test_one_bit(self):
        for word, expected in (("1", 2608509875908748929097035), ("0", None)):
            z = replay(word)
            self.assertEqual(source(word, z), expected)
            self.assertEqual(z.trials[0].gates, "010" if int(word) else "101")
            self.assertEqual(z.reports, (140039, 209576) if int(word) else ())

    def test_actual_copy_and_return(self):
        z = replay("01", scan=True)
        self.assertEqual(z.vertical, (348650, 418187))
        self.assertEqual(z.reports, z.vertical)
        self.assertEqual(tuple(r.gates for r in z.trials), ("101", "010"))
        self.assertEqual(tuple(r.pulses for r in z.trials), ("1111", "1100"))

    def test_reverse_one_head(self):
        a = replay("0", flip=0)
        b = replay("1", flip=0)
        self.assertEqual(a.reports, (140039, 209576))
        self.assertEqual(b.reports, ())
        self.assertEqual(a.trials[0].written, 0)
        self.assertEqual(b.trials[0].written, 1)
        with self.assertRaises(ValueError):
            replay("11", flip=1)


if __name__ == "__main__":
    unittest.main()
