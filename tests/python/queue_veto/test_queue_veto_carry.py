import os
from pathlib import Path
import unittest

from research.queue_veto.carry.queue_veto_carry import appointment, replay


class CarryTests(unittest.TestCase):
    def test_aperture(self):
        self.assertEqual(appointment(), (269153, 39256212, 78781016))

    def test_new_rays(self):
        c = replay(3)
        self.assertEqual(c.taps[:8], (-9, -15, -16, -24, -25, -27, -29, -33))
        self.assertEqual((c.previous_mask, c.last, c.next_mask), (65377, 130913, 524129))

    @unittest.skipUnless(os.environ.get("CARRY_NATIVE"), "supply path to compiled queue_veto_carry")
    def test_past_latch(self):
        exe = Path(os.environ["CARRY_NATIVE"]).resolve()
        self.assertEqual(replay(3, True, runner_path=exe), replay(3, backend="python"))
        c = replay(7, True, runner_path=exe)
        self.assertEqual((c.previous_mask, c.last, c.next_mask), (268435297, 402653025, 2147483489))
        self.assertGreater(c.previous_mask, c.deadline+2100092)
        self.assertEqual(c.taps[22], -74)


if __name__ == "__main__":
    unittest.main()
