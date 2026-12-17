import unittest

from research.drum.pitch_logic_east.drum_pitch_logic_east_nine import GAP, install, replay
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card
from research.general.orbits.orbits import EXE

STOP = Card("stop", True, 0)
TRIPLE = Card("triple", False, 2)


class PitchEasternNineTests(unittest.TestCase):
    def test_only_two_sites_change(self):
        self.assertEqual(len(GAP), 18)
        rows = [install((STOP, TRIPLE), u) for u in range(4)]
        for row, expected in zip(rows, ([], [219], [209], [209, 219])):
            self.assertEqual(row.start, rows[0].start)
            self.assertEqual([i for i in range(row.start, 698) if row[i] != rows[0][i]], expected)

    def test_single_lamp_suppresses_report(self):
        cards = (STOP, TRIPLE)
        _, trace, events = replay(cards, 2)
        self.assertEqual(trace, [2, 1, 1])
        self.assertEqual(events[0].reports, "100000000")
        self.assertEqual(events[0].sends, "000000100")
        self.assertEqual(events[1].sends, "000000000")
        _, changed, after = replay(cards, 2, flip=True)
        self.assertEqual(changed, [0, 0, 0])
        self.assertEqual(after[0].reports, "000000000")
        self.assertEqual(after[0].sends, "000000000")

    def test_delayed_triple(self):
        for u in range(4):
            for flip in (False, True):
                packet = u ^ (2 if flip else 0)
                _, trace, events = replay((TRIPLE, STOP), u, wait=2, flip=flip)
                self.assertEqual(trace, [packet, u & 1, u & 1])
                self.assertEqual(events[0].sends, "001001001" if packet >= 2 else "000000000")
                self.assertEqual(events[1].reports, "000000000")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_python_reference_and_tail(self):
        cards = (Card("choose", True, 1),)
        actual = replay(cards, 1, "scalar", flip=True)
        other = replay(cards, 1, "python", "0111001", flip=True)
        self.assertEqual(actual[1:], other[1:])
        self.assertEqual(actual[2][0].sends, "000010000")

    def test_invalid_program(self):
        with self.assertRaises(ValueError):
            replay((), 0)
        with self.assertRaises(ValueError):
            install((STOP,), 0, wait=-1)


if __name__ == "__main__":
    unittest.main()
