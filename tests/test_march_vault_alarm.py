import unittest
from itertools import product

from research.march.vault_alarm.march_vault_alarm import install, observe, report
from research.general.orbits.orbits import cone


class AlarmTests(unittest.TestCase):
    def test_all_gates_at_site_zero(self):
        for f, x, y in product(range(16), range(2), range(2)):
            row = install(x, y, f)
            _, first = observe(row, 6262)
            expected = 6053 if f >> (x+2*y) & 1 else None
            self.assertEqual(first, expected, (f, x, y))

    def test_stored_xor(self):
        n, m = 5, 3
        t = report(n, m)
        for x, y in product(range(2), repeat=2):
            _, first = observe(install(x, y, 6, n, m), t+143)
            self.assertEqual(first, t if x ^ y else None)

    def test_other_backend(self):
        row = install(1, 0, 2)
        self.assertEqual(observe(row, report(), "python")[1], 6053)

    def test_literal_pins_only(self):
        base = install(0, 0, 6)
        for x, y in product(range(2), repeat=2):
            row = install(x, y, 6)
            self.assertEqual((row.start, row.left, row.right),
                             (base.start, base.left, base.right))
            lo = 1001*3+17
            self.assertEqual(cone(row, lo+3, lo+5), f"{x}{y}")
            self.assertEqual(cone(row, 0, lo+3), cone(base, 0, lo+3))
            self.assertEqual(cone(row, lo+5, lo+28), cone(base, lo+5, lo+28))
