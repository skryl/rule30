"""Check ordinary delayed activation and separate four-way interventions."""

from pathlib import Path
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_rotor_gate import install, replay
from research.hidden_tile.follow.hidden_tile_follow_rotor_gate_proof import lean


class RotorGate(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(lean(), Path(REPO_ROOT, "Rule30", "HiddenFollowRotorGateCheck.lean").read_text())

    def test_independent_masks(self):
        rows = [install(a, b) for a, b in ("00", "10", "01", "11")]
        self.assertEqual(len({x.left for x in rows}), 1)
        self.assertEqual(len({x.right for x in rows}), 1)
        self.assertEqual(len({x.data[:8654] for x in rows}), 1)
        self.assertTrue(all(x.start == 0 for x in rows))
        base = int(rows[0].data, 2)
        f, g, both = [int(x.data, 2) ^ base for x in rows[1:]]
        self.assertEqual((f & g, f | g), (0, both))
        self.assertTrue(f and g)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_first_overlap(self):
        for f, g, k in (("1", "1", 0), ("101", "011", 2), ("011", "111", 1),
                        ("100001", "000001", 5)):
            answer = replay(f, g)
            self.assertEqual(answer.hit, (31172+11940*k, "0"))
            self.assertEqual(answer.contact, 6432+3060*k)
            self.assertEqual(answer.pins, ("1000", "1000", "1000", "1001", "1110"))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_silent(self):
        self.assertIsNone(replay("101", "010").hit)
        x = install("101", "010")
        for k in range(3):
            t = 6432+3060*k
            _, pins = sample(x, [(t+r, t+r+345, 4) for r in range(5)])
            self.assertEqual(pins, ["1000", "1000", "1011", "0101", "1010"])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late_xor(self):
        result = replay("101", "011", diagnostic=True)
        self.assertEqual(result.trials, ((0, 0, "0", 55052, "1"), (0, 1, "1", 55052, "0"),
                                         (1, 0, "1", 55052, "0"), (1, 1, "0", 55052, "1")))


if __name__ == "__main__":
    unittest.main()
