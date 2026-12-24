import io
import unittest
from contextlib import redirect_stdout

from research import REPO_ROOT
from research.coupler.stripe_quartet.coupler_stripe_quartet_signal import (
    pulse, recover, trials,
)
from research.coupler.stripe_quartet.coupler_stripe_quartet_signal_table import (
    certificate, lean,
)
from research.general.orbits.orbits import EXE


def electronics(half, p):
    """Evolve six raw sites on an independent scalar complementary drive."""
    drive = [half >> i & 1 for i in range(p)]
    drive += [1-q for q in drive]
    cells = [0]*6
    for _ in range(10):
        output = []
        for q in drive:
            output.append(cells[-1])
            x = [1, 1-q]+cells
            cells = [x[i] ^ (x[i+1] | x[i+2]) for i in range(6)]
    expected = sum(q << i for i, q in enumerate(drive[1:]+drive[:1]))
    delta = [a ^ b for a, b in zip(output, output[1:]+output[:1])]
    return "".join(map(str, output)), "".join(map(str, delta)), expected


class QuartetSignalTests(unittest.TestCase):
    def test_table(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        src = REPO_ROOT / "Rule30" / "CouplerStripeQuartetSignalTable.lean"
        self.assertEqual(out.getvalue(), src.read_text())
        codes, edges, scores = certificate()
        self.assertEqual(len(codes), 4096)
        self.assertEqual(sum(i < 171 for i in codes.values()), 279)
        self.assertEqual(len(edges), 171)
        self.assertTrue(all(x != y for x, y, _, _ in edges))
        self.assertLess(max(scores.values()), 64)

    def test_complementary_drives(self):
        for p in (2, 4, 8):
            for half in range(1 << p):
                raw, delta, expected = electronics(half, p)
                self.assertEqual(pulse(raw), expected)
                self.assertEqual(pulse(delta, True), expected)

    def test_actual_writes(self):
        rows = trials(backend="python")
        self.assertEqual([z[2:4] for z in rows], [(126, 2034)]*2)
        self.assertEqual([z[1:] for z in rows], [z[1:] for z in trials()])
        self.assertEqual(rows[1][4], "1000100111000001")

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for comparison waits")
    def test_comparison(self):
        rows = trials(comparison=True)
        self.assertEqual([z[2:4] for z in rows], [(126, 4260)]*2)
        self.assertNotEqual(rows[0][5], rows[1][5])

    def test_long_distance(self):
        # One recorded 32-tick target from the optional full --rank 2 --compare replay.
        raw = "01000101111000001110000101000100"
        self.assertEqual(recover(raw, 1, 433269-2331), (214124, (1, 0)))

    def test_bad_trace(self):
        with self.assertRaises(ValueError):
            pulse("0010", changes=True)
        with self.assertRaises(ValueError):
            recover("000", 0, 0)
