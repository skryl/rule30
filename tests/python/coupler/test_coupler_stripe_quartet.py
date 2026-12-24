import io
import unittest
from contextlib import redirect_stdout

from research import REPO_ROOT
from research.coupler.stripe_quartet.coupler_stripe_quartet import check, pair, single
from research.coupler.stripe_quartet.coupler_stripe_quartet_table import lean, step
from research.general.orbits.orbits import EXE


class QuartetTests(unittest.TestCase):
    def test_generated_certificates(self):
        for i in range(4):
            text = io.StringIO()
            with redirect_stdout(text):
                lean(i)
            src = REPO_ROOT / "Rule30" / f"CouplerStripeQuartetCert{i}.lean"
            self.assertEqual(text.getvalue(), src.read_text())

    def test_all_short_sources(self):
        for p in (2, 4, 8):
            for word in range(1 << p):
                src = word | (((1 << p)-1-word) << p)
                for s in range(32):
                    seen = 0
                    for t in range(2*p+18):
                        seen |= 1 << (s >> 3)
                        if seen == 15:
                            break
                        s = step(s, src >> (t % (2*p)) & 1)
                    self.assertEqual(seen, 15)

    def test_one_cell(self):
        for p, k in ((2, 8), (4, 29), (8, 400)):
            case = single(p)
            self.assertEqual(case[2], k)
            observed = check(*case, backend="python")
            self.assertEqual(set(observed[1]), set("0123"))
            self.assertEqual(observed[1:], check(*case)[1:])

    def test_pin(self):
        for low in ((), (0,), (1,)):
            x, y = pair("pin", low, "python")
            self.assertEqual(x[:2], y[:2])
            self.assertEqual(x[1], 118 if low else 30)
            self.assertNotEqual(x[3], y[3])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for comparison waits")
    def test_swapped_comparison(self):
        x, y = pair("compare")
        self.assertEqual(x[:2], (2331, 30))
        self.assertEqual(y[:2], x[:2])
        self.assertNotEqual(x[3], y[3])
