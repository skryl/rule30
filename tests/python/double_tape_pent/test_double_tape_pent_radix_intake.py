import unittest
from itertools import product

from research.double_tape_pent.radix_intake.double_tape_pent_radix_intake import Intake, Reading, alarm, replay


class RadixIntakeTest(unittest.TestCase):
    def test_complete_path(self):
        for b, k, edit in product(range(2), (0, 1, 124), (None, "source", "slot")):
            w = 1-b
            carried = w ^ (edit == "source")
            consumed = carried ^ (edit == "slot")
            raw = replay(b, k, edit=edit, left="0110", right="10111")
            self.assertEqual(raw, Reading(w, carried, carried, consumed, 2*(1-consumed), consumed))

    def test_station_only(self):
        low, changes = alarm(0)
        high, other = alarm(1)
        self.assertEqual(changes, other)
        self.assertEqual(low.duration, 9732)
        self.assertEqual(low.date, 2021270)
        self.assertEqual(low.station, 294425)
        self.assertEqual(changes, {"source": (551, 294168), "slot": (6693, 294419)})
        self.assertEqual(low.row.start, high.row.start)
        self.assertEqual(len(low.row.data), len(high.row.data))
        differences = [i for i, pair in enumerate(zip(low.row.data, high.row.data))
                       if pair[0] != pair[1]]
        self.assertEqual(differences, [low.station-low.row.start])
        self.assertFalse(low.result())
        self.assertTrue(high.result())
        for change in changes.values():
            self.assertTrue(low.result(flip=change))
            self.assertFalse(high.result(flip=change))

    def test_delay(self):
        for k in (0, 1, 79):
            pulse = Intake(k)
            self.assertEqual(pulse.slot(), (9+k, -8-k))
            self.assertEqual(len(pulse.load("101101")), 3054+11*k)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Intake(-1)
        with self.assertRaises(ValueError):
            replay(2)
        with self.assertRaises(ValueError):
            alarm(2)


if __name__ == "__main__":
    unittest.main()
