"""A single generated raw bit drives later signed arithmetic blocks."""

from pathlib import Path
import unittest

from research.general.grid_revisit import grid_revisit_pulse23_restart as restart
from research.general.grid_revisit import grid_revisit_pulse23_restart_certificate as cert
from research.general.orbits.orbits import EXE


class Restart(unittest.TestCase):
    def test_initial_pin_is_the_only_difference(self):
        blocks = ("++--", "+.-", "", "++")
        a, pa = restart.layout(0, blocks)
        b, pb = restart.layout(1, blocks)
        self.assertEqual(pa, pb)
        self.assertEqual((a[-79], b[-79]), (0, 1))
        self.assertEqual(int(a.data, 2) ^ int(b.data, 2), 1 << 79)

    def test_incoming_counts(self):
        for pin in (0, 1):
            for m in (0, 1, 4):
                _, reports = restart.replay(pin, ("+-", "+" * m, ""), backend="python")
                self.assertEqual([r.count for r in reports],
                                 [pin, m + (1-pin), int(m == 0 and pin)])
                for report in reports:
                    self.assertIn(report.marker, restart.MARKS)
                    self.assertEqual(report.zero, int(report.count == 0))

    def test_intervention_controls_all_later_balanced_blocks(self):
        blocks = ("+", "++--", "", "+.-", "", "+-")
        _, ordinary = restart.replay(0, blocks)
        for i in range(len(blocks)-1):
            _, trial = restart.replay(0, blocks, flip=i)
            self.assertEqual(ordinary[:i+1], trial[:i+1])
            for j in range(i+1, len(blocks)):
                self.assertEqual(trial[j].count, 1-ordinary[j].count)
                self.assertEqual(trial[j].zero, 1-ordinary[j].zero)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_signed_and_reset(self):
        blocks = ("+" * 50 + "-" * 50, "+" * 116, "")
        for pin in (0, 1):
            _, ordinary = restart.replay(pin, blocks)
            _, trial = restart.replay(pin, blocks, flip=0)
            self.assertEqual([r.count for r in ordinary], [pin, 117-pin, 0])
            self.assertEqual([r.count for r in trial], [pin, 116+pin, 0])

    def test_open_tail_certificate(self):
        root = Path(__file__).resolve().parents[3]
        lean = root / "Rule30" / "GridRevisitPulse23RestartCheck.lean"
        groups, edges = cert.table()
        self.assertEqual((len(groups), len(edges)), (218, 225))
        self.assertIn(cert.source(), lean.read_text())

    def test_errors(self):
        for blocks in ((), ("!",), ("-",), ("-+",)):
            with self.assertRaises(ValueError):
                restart.replay(0, blocks)
        with self.assertRaises(ValueError):
            restart.replay(0, ("+", ""), flip=1)
        with self.assertRaises(ValueError):
            restart.replay(2, ("",))


if __name__ == "__main__":
    unittest.main()
