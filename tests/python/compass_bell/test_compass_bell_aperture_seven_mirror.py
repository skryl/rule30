import unittest

from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import replay as ordinary
from research.compass_bell.seven_mirror.compass_bell_aperture_seven_mirror import replay


class OneActiveInstruction(unittest.TestCase):
    def test_request(self):
        self.assertFalse(ordinary("0000", 2).marked)
        x = replay("0000", ticks=2)
        self.assertEqual((x.old_phase, x.new_phase, x.change_in_bits), (27, 42, 846))
        self.assertEqual(x.first_physical, 1)
        self.assertGreater(x.source_mark_step, x.trigger_step)

    def test_suppress(self):
        self.assertTrue(ordinary("0001", 2).marked)
        x = replay("0001", ticks=2)
        self.assertEqual((x.old_phase, x.new_phase, x.change_in_bits), (42, 27, -846))
        self.assertIsNone(x.first_physical)
        self.assertIsNone(x.source_mark_step)

    def test_emitted(self):
        self.assertEqual(ordinary("1101", 3).data_ticks, 2)
        x = replay("1101", cut=1)
        self.assertEqual((x.old_phase, x.new_phase, x.change_in_bits), (100, 85, -846))
        self.assertIsNone(x.first_physical)
        self.assertGreater(x.trigger_step, 659880)


if __name__ == "__main__":
    unittest.main()
