"""Replay the absolute-site signals and the short-word obstruction."""

from itertools import product
from unittest import TestCase

from research.compass.ring.compass_ring import encode
from research.compass.ring_sensor.compass_ring_sensor import band, column, covers, date, delayed, meter, recover
from research.general.orbits.orbits import sample


class TestRingSensor(TestCase):
    def test_all_short_tapes(self):
        for n in range(4):
            for symbols in product("01", repeat=n):
                w = "".join(symbols)
                _, trace = column(w, band(max(0, n-1), True))
                self.assertEqual(recover(trace), w)
                self.assertEqual(meter(trace, confirm=True) is not None, w == "001")
                if n:
                    self.assertIsNone(recover(trace[:-1]))

    def test_whole_patch(self):
        for w in ("", "0", "1"):
            expected = column(w, 6, preparation="full")[1]
            self.assertEqual(column(w, 6, "python")[1], expected)
            self.assertEqual(column(w, 6, preparation="direct")[1], expected)

    def test_distinction(self):
        self.assertEqual(delayed(0, preparation="direct")[1:], (42, 44))
        self.assertEqual(delayed(0, "python")[1:], (42, 44))
        z = column("00", 6)[1]
        self.assertEqual(meter(z), date(1))
        self.assertIsNone(meter(z, confirm=True))

    def test_coverage(self):
        self.assertTrue(covers())
        x = encode("")
        for i, delay in [(-3561, 2464), (1203, 0)]:
            _, rows = sample(x, [(delay+t, i, 5) for t in range(516)])
            self.assertEqual(len(set(rows)), 32)
            self.assertEqual(len({"".join(u[0] for u in rows[t:t+5])
                                  for t in range(512)}), 32)

    def test_arguments(self):
        with self.assertRaises(ValueError):
            column("", -1)
        with self.assertRaises(ValueError):
            column("", 0, preparation="other")
