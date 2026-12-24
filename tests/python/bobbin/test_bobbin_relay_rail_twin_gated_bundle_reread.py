import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_reread import (
    OFFSET, Reading, exact, launch, observe, pair, rear_date,
)


class RereadTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {(b, c): pair(b, c) for b in (0, 1) for c in (0, 1)}

    def test_modified_zero_and_xor(self):
        for (b, c), row in self.rows.items():
            with self.subTest(b=b, c=c):
                result = observe(row, 787, 3)[1]
                self.assertEqual(result, Reading(1, 1-b, str(b)*3, b ^ c, (1-b, c), b))

    def test_common_exterior(self):
        for row in self.rows.values():
            self.assertEqual(row.left, self.rows[0, 0].left)
            self.assertEqual(row.right, "0")
            self.assertEqual(row.start, 1-OFFSET)
        for c in (0, 1):
            self.assertEqual(self.rows[0, c].data[:OFFSET+277],
                             self.rows[1, c].data[:OFFSET+277])

    def test_full_rear(self):
        for c in (0, 1):
            result = observe(launch(0, 0, 0, 0, 0, c), 619, 10)[1]
            self.assertEqual(result, Reading(1, 4, "000", c, (4, c), 10))

    def test_after_underflow(self):
        result = observe(launch(0, 0, 0, 0, 0, 1), 624, 1)[1]
        self.assertEqual(result, Reading(0, None, "", None, None, None))

    def test_reference(self):
        row, bias = exact(0, 0, 0, 1)
        result = observe(row, bias, 1, backend="python")[1]
        self.assertEqual(result, Reading(1, 0, "111", 0, (0, 1), 0))
        self.assertEqual(result, observe(row, bias, 1)[1])

    def test_schedule(self):
        for c in (0, 1):
            for r in range(4):
                t, site = rear_date(13094, c, r)
                tail = 251 if r == 0 else 304+7*c
                d = 15*(634+62+r)+tail+1
                self.assertEqual(t, 958+15*634+(1 << (13094+15*r))-d)
                self.assertEqual(site, t-907)

    def test_edges(self):
        with self.assertRaises(ValueError):
            exact(0, 0, 1, 1)
        with self.assertRaises(ValueError):
            pair(1, 2)
        with self.assertRaises(ValueError):
            rear_date(13094, 1, -1)
        with self.assertRaises(ValueError):
            observe(self.rows[0, 0], 787, -1)


if __name__ == "__main__":
    unittest.main()
