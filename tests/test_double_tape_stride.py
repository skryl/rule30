"""Direct light cones for geometric shifts, isolated edits and contact."""
import unittest

from research.double_tape.overview.double_tape import _stock
from research.double_tape.stride.double_tape_stride import (
    CASES, PULSE, SINGLE, Step, counter, echo, flight, gates, onset, program,
)
from research.general.orbits.orbits import cone


class Stride(unittest.TestCase):
    def test_passive_geometry(self):
        self.assertEqual(counter(0, "+=-", "110100101", "10110101", "python"),
                         [Step(2210, 219, 1, 1), Step(3410, 339, 1, 1),
                          Step(3600, 459, 0, 0)])
        for c, tail in ((1, ""), (4, "111"), (10, "00"*200)):
            self.assertEqual(counter(c, "-", "10011", tail),
                             [Step(190, 219, c-1, int(c > 1))])
        self.assertEqual(program("+-"), program("=="))
        with self.assertRaises(ValueError):
            counter(0, "-")

    def test_toggles(self):
        for n in (0, 1, 4):
            for mask in (SINGLE, PULSE):
                for p, q in CASES:
                    stop = 909*n+104
                    raw = cone(flight(n, p, q, mask), -124, stop)
                    changed = {i-124 for i, (x, y) in enumerate(zip(raw, _stock(-124, stop+124)))
                               if x != y}
                    expected = {-7} if mask == SINGLE else {-16, -14, -11, -9, -7}
                    self.assertEqual(changed, (expected if p else set()) |
                                     ({909*n-2} if q else set()))

    def test_first_nonlinear_site_and_two_single_edits(self):
        for n in (0, 1, 2, 4):
            self.assertEqual(onset(n), (1010*n+4, 1010*n-4))
            for (p, q), a in zip(CASES, gates(n, backend="python")):
                self.assertEqual(a[0], str(int(not p or q)))
                self.assertEqual(a[2], str(1-p*q))
                if n % 4 == 0:
                    self.assertEqual(a[5], f"{1-p*q}1")

    def test_ten_cell_pulse(self):
        for n in (0, 1, 2, 4, 8):
            for (p, q), a in zip(CASES, gates(n, PULSE, "python")):
                self.assertEqual(a[0], str(int(not p or q)))
                self.assertEqual(a[1], str(int(p and not q)))
                if n % 2 == 0:
                    self.assertEqual(a[4], str(1-p*q))
                if n % 4 == 0:
                    self.assertEqual(a[3], str(p*q))

    def test_westward_response(self):
        samples = echo(30, "python")
        self.assertEqual(samples[-1][0], (1591, -255, 25))
        self.assertTrue(all(solo[3] == "1" and both[3] == "0" and
                            solo[6] == "0" and both[6] == "1"
                            for _, _, _, solo, both in samples))


if __name__ == "__main__":
    unittest.main()
