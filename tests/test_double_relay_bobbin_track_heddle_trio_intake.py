import unittest

from research.double_relay_bobbin_track.heddle_trio_intake.double_relay_bobbin_track_heddle_trio_intake import replay


class TestIntake(unittest.TestCase):
    def test_contact(self):
        for raw in ("01", "10"):
            actual = replay(raw)
            upstream = replay(raw, edit="upstream")
            self.assertEqual(upstream, replay(raw, edit="input"))
            self.assertEqual(actual, replay(raw[::-1], edit="upstream"))
            for k, (a, b) in enumerate(zip(actual, upstream)):
                self.assertNotEqual(a[1], b[1])
                self.assertEqual(a[1][0] != b[1][0], k % 3 != 1)

    def test_delay(self):
        for raw in ("01", "10"):
            result = replay(raw, rounds=100)
            for i, tape, parent in result:
                if parent % 3 == 1:
                    self.assertEqual(tape[0], "1")
                    self.assertEqual(i-result[parent][0], 11 if raw[1] == "1" else 3)
