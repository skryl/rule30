import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_store as store
from research.general.lamp_stop.borrow_script import Op, Sub


@unittest.skipUnless(store.EXE.is_file(), "requires the native orbit_fast runner")
class StoreTests(unittest.TestCase):
    def check(self, z, lower, high):
        self.assertEqual(z.station[0], z.station[1])
        self.assertEqual(z.station[2:], f"0{high}1")
        self.assertEqual(z.next_pair[0], str(1-high))
        self.assertEqual(z.gate, str(high & (1-int(z.next_pair[1]))))
        self.assertEqual(z.passes, lower+str(high))
        w = len(lower)+1
        start = int(z.passes[::-1], 2)
        for q, bits in enumerate(z.counter):
            self.assertEqual(int(bits[::-1], 2), (start+q) % (1 << w))

    def test_joint_and_pins(self):
        a = store.install("0", "00101", r=3, wait=1, program="AS")
        row = a.board.row(0)
        self.assertEqual("".join(str(row[j]) for j in range(-56, 1)),
                         store.digits(store.wall(0, -56, 57)))
        for j, p in enumerate(a.board.pins):
            y = a.board.row(1 << j)
            self.assertEqual([i+row.start for i, (x, z) in
                              enumerate(zip(row.data, y.data)) if x != z], [p])

    def test_compare(self):
        for lower in ("", "0", "1"):
            for bits, high in (("11", 0), ("10", 1)):
                z = store.replay(bits, lower, "000", program="AS", wait=9)
                self.assertEqual(z.failures, (0,) if high else ())
                self.check(z, lower, high)

    def test_fitted_digit(self):
        jobs = (Op(6, 1), Sub("000"), Op(6, 1))
        for bits, flip, high in (("11", None, 1), ("11", 2, 0), ("10", 2, 1)):
            z = store.replay(bits, "0", "0010", jobs, r=4, wait=25, program="AS", flip=flip)
            self.assertEqual(z.digits, "0010")
            self.assertEqual(z.stages, "1001" if high else "0110")
            self.assertIn(14, z.failures)
            self.check(z, "0", high)

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_STORE"), "requires RULE30_SHIFT_STORE")
    def test_weighted(self):
        for high in (0, 1):
            self.check(store.replay(str(high), "1", "000"), "1", high)

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_STORE"), "requires RULE30_SHIFT_STORE")
    def test_seed(self):
        self.assertNotEqual(store.verify_seed(), "python")

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_STORE"), "requires RULE30_SHIFT_STORE")
    def test_full_carry(self):
        for lower in ("00", "10", "01", "11"):
            for bits, high in (("11", 0), ("10", 1)):
                z = store.replay(bits, lower, "000", program="AS")
                self.assertEqual(z.counter[1][2], str(high ^ (lower == "11")))
                self.check(z, lower, high)
        for flip, high in ((None, 1), (2, 0)):
            z = store.replay("11", "11", "00100", program="AS", r=3, wait=2, flip=flip)
            self.check(z, "11", high)


if __name__ == "__main__":
    unittest.main()
