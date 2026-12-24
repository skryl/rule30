"""Direct Rule 30 contacts at two successive funded admissions."""

import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain import (
    SPAN, Visit, cell, compact, debit_at, exact, guard_at, observe,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import START


class TestChain(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [compact(b, 1) for b in (0, 1)]
        cls.traces = [observe(row, 786, 1, 1)[1] for row in cls.rows]

    def test_front_and_rear(self):
        self.assertEqual(self.traces[0], (Visit(1, 1, 1, 1, 1), Visit(0, 1, 0, 1, 1)))
        self.assertEqual(self.traces[1], (Visit(1, 1, 1, 1, 1), Visit(1, 1, 1, 0, None)))

    def test_shared_exterior(self):
        a, b = self.rows
        self.assertEqual(len(a.data), len(b.data))
        self.assertEqual(len(a.data), len(compact(0, 0).data)+SPAN)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.right, b.right)
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:START+277], b.data[:START+277])

    def test_contacts(self):
        self.assertEqual(cell(1, 0, 0, 128), (2715, 24790))
        self.assertEqual(cell(1, 1, 0, 128), (0, 279))
        self.assertEqual(debit_at(786, 1, 0), (15313, 36397))
        self.assertEqual(debit_at(786, 1, 1), (30178, 29466))
        self.assertEqual(guard_at(786, 1, 1), (30194, 29481))
        for r in range(7):
            t, x = debit_at(17, 7, r)
            self.assertEqual(debit_at(17, 7, r+1), (t+14865, x-6931))

    def test_python(self):
        self.assertEqual(observe(self.rows[0], 786, 1, 1, backend="python")[1], self.traces[0])

    def test_exact_zero(self):
        row, bias = exact(0, 0, 0, 0)
        self.assertEqual(observe(row, bias, 0, 0)[1], (Visit(0, 0, 0, 1, 1),))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            cell(1, 2, 3, 4)
        with self.assertRaises(ValueError):
            compact(1, -1)
        with self.assertRaises(ValueError):
            observe(self.rows[0], 786, 1, -1)
        with self.assertRaises(ValueError):
            exact(0, 1, 0, 0)


if __name__ == "__main__":
    unittest.main()
