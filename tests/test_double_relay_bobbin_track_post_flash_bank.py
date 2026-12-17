import unittest

from research.double_relay_bobbin_track.post_flash_bank.double_relay_bobbin_track_post_flash_bank import (
    changes, deadline, early, east, exponent, load, replay,
)
from research.general.orbits.orbits import sample


class TestBank(unittest.TestCase):
    def test_halting_and_survival(self):
        for v in ("", "000", "001", "101"):
            with self.subTest(bits=v):
                result = replay(v)
                self.assertEqual(result.end, deadline(len(v)))
                self.assertEqual(result.alarm, None if "1" in v else result.end)
                self.assertEqual(result.survivors, "01"*v.count("1"))
                self.assertEqual(result.written, result.delayed)
                self.assertEqual(exponent(len(v)), result.end.bit_length() +
                                 (east(len(v))+9+result.end)//2)

    def test_rewrite_after_reads(self):
        for a, b in (("101", "000"), ("000", "011"), ("101", "010")):
            with self.subTest(change=(a, b)):
                result = replay(a, b)
                self.assertEqual(result.heads, "".join("10" if x == "0" else "01" for x in a))
                self.assertEqual(result.written, "".join("0"+x for x in b))
                self.assertEqual(result.alarm is None, "1" in b)

    def test_first_cell_and_fast_returns(self):
        for w in ("0", "1"):
            a = load("0"+w, "python")
            b = load("1"+w, "python")
            delta = [j for j in range(len(a.data)) if a[j] != b[j]]
            self.assertEqual((a.left, a.right), (b.left, b.right))
            self.assertEqual(delta, [east(2)-1])
            for board, high in ((a, "0"), (b, "1")):
                self.assertEqual(early(board, 4), ["0"+high]*4)
                rays = [(256*i+3, east(2)+256*i+1, 2) for i in range(4)]
                self.assertEqual(sample(board, rays, "python")[1], ["0"+high]*4)

    def test_entire_changed_patch(self):
        # The two cones of each finite difference lie within these intervals.
        # Outside, both versions have identical fixed tails.
        a, b = "101", "010"
        versions = ["001", "011", b]
        row = load(a)
        for i, target in enumerate(versions):
            t = 65*i+4
            cone = [(t, -t, len(row.data)+2*t)]
            altered = sample(row, cone, flips=changes(a, b))[1]
            direct = sample(load(target), cone)[1]
            self.assertEqual(altered, direct)

    def test_validation(self):
        with self.assertRaises(ValueError):
            load("102")
        with self.assertRaises(ValueError):
            replay("01", "0")


if __name__ == "__main__":
    unittest.main()
