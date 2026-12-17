from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE
from research.watch_head_canal.lane_growth.watch_head_canal_lane_growth import build, growth, inputs, replay, second_end, sender


class CanalLaneGrowth(TestCase):
    def test_first_letters(self):
        self.assertEqual(inputs("00"), (17, 11, 54))
        self.assertEqual(inputs("01"), (17, 11, 54))
        self.assertEqual(inputs("10"), (17, 12, 6930))
        self.assertEqual(inputs("11"), (17, 12, 6930))
        self.assertEqual(sender("10") ^ sender("00"), 1 << 17)
        self.assertEqual(sender("10") ^ sender("11"), 1 << 12)
        self.assertEqual(sender("00") ^ sender("01"), 1 << 11)

    def test_physical_layout(self):
        x = build("10")
        for w in ("00", "01", "10", "11"):
            y = build(w, n=9)
            self.assertEqual(y.start-x.start, 41*9)
            self.assertEqual((x.left, x.right, x.data[:-21]),
                             (y.left, y.right, y.data[:-21]))
            self.assertEqual(len(y.right), 36)
            self.assertEqual(len(y.left), 533)

    def test_second_command(self):
        self.assertEqual(second_end("00"), 486)
        self.assertEqual(second_end("01"), 522700654994118)
        self.assertEqual(second_end("10"), 7362)
        self.assertEqual(second_end("11"), 4181605239958434)

    def test_expansion(self):
        for rounds in (0, 1, 5, 257):
            for w, size in (("01", 8), ("11", 10)):
                k, tape = growth(w, rounds)
                self.assertEqual(k, 7+14*rounds)
                self.assertEqual(len(tape), size+14*rounds)

    @skipUnless(EXE.is_file(), "build orbit_fast for the five-cone replay")
    def test_real_cones(self):
        self.assertEqual(replay("00"), (0x4E82F5, -77039, 1959))
        self.assertEqual(replay("01"), (0xF1F6F2, -77039, 1959))
        self.assertEqual(replay("10"), (0xA23800, 0, None))
        self.assertEqual(replay("11"), (0x8E2AFB, -77531, 1644))
        self.assertEqual(replay("10", veto=True), (0x13209A, -68675, 1366))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            inputs("101")
        with self.assertRaises(ValueError):
            growth("10", 2)
        with self.assertRaises(ValueError):
            replay("11", veto=True)
