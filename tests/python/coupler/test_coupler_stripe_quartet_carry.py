import io
import unittest
from contextlib import redirect_stdout

from research import REPO_ROOT
from research.coupler.stripe_quartet.coupler_stripe_quartet_carry import (
    cascade, loaded, offset,
)
from research.coupler.stripe_quartet.coupler_stripe_quartet_carry_table import (
    lean, ranks, six,
)
from research.general.orbits.orbits import EXE


class QuartetCarryTests(unittest.TestCase):
    def test_paired_depth_certificate(self):
        output = io.StringIO()
        with redirect_stdout(output):
            lean()
        path = REPO_ROOT / "Rule30" / "CouplerStripeQuartetCarryTable.lean"
        self.assertEqual(output.getvalue(), path.read_text())
        scores = ranks()
        self.assertEqual(len(scores), 4096)
        for (x, y), depth in scores.items():
            self.assertLess(depth, 13 if (x ^ y) & 32 else 9)
            for q in (0, 1):
                u, v = six(x, q), six(y, 1-q)
                if (x ^ y ^ u ^ v) & 32 == 0:
                    self.assertLess(scores[u, v], depth)

    def test_loads(self):
        results = loaded(1, "python")
        self.assertEqual(results, loaded(1))
        self.assertEqual(results[0, 1], ("0000110001001110", "0001010011010010"))
        self.assertEqual(len(set(z[1] for z in results.values())), 4)

    def test_single(self):
        for p, target, first in ((2, 16, 210), (4, 37, 343), (8, 408, 3490)):
            _, k, dates = offset(p, 2, "python")
            self.assertEqual(k, target)
            self.assertEqual(dates[0], (first, first+2))
            self.assertEqual(offset(p, 2)[2], dates)
        with self.assertRaises(ValueError):
            offset(2, 4)

    def test_one_changed_site(self):
        a, b = cascade("pin", "python")
        self.assertEqual(a[1:3], (38, 105))
        self.assertEqual(a[3][0], 107)
        self.assertEqual(b[1:3], (126, 2034))
        self.assertEqual(b[3][0], 2036)
        self.assertEqual([p[1:] for p in cascade()], [a[1:], b[1:]])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for comparison waits")
    def test_comparison(self):
        a, b = cascade("compare")
        self.assertEqual(a[3][:2], (2333, 2338))
        self.assertEqual(b[1:3], (126, 4260))
        self.assertEqual(b[3][:3], (4260, 4264, 4268))
