import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_alarm import (
    MARKER,
    run,
)


class PulseAlarmTest(unittest.TestCase):
    def test_phase_free_word(self):
        self.assertEqual(len(MARKER), 210)
        for n in (0, 3, 5, 8):
            result = run([(n, 2)])
            self.assertEqual(result.exhausted, n % 5 == 3)
            if not result.exhausted:
                self.assertIsNone(result.earliest_end)
            else:
                self.assertGreater(result.earliest_end, result.release)

    def test_before_any_count(self):
        result = run([])
        self.assertIsNone(result.earliest_end)
        self.assertFalse(result.exhausted)


if __name__ == "__main__":
    unittest.main()
