import unittest

from research.drum.east.drum_east import STATES, install, replay


class DrumEastTests(unittest.TestCase):
    def test_all_phases(self):
        for n in (0, 1, 3, 12):
            for c in range(4):
                _, launch, stop, bit, trials = replay(n, c)
                self.assertEqual(launch, (65*n+153, 140-30*n))
                self.assertEqual(stop, (65*n+546, -253-30*n))
                self.assertEqual(bit, (n+c) % 2)
                self.assertEqual(trials, 5)

    def test_shared_west(self):
        rows = [install(3, c) for c in range(4)]
        self.assertEqual(len(set(STATES)), 4)
        self.assertEqual(len({row.data[:209-row.start] for row in rows}), 1)
        self.assertEqual(len({row[209] for row in rows}), 2)

    def test_tails_and_backend(self):
        for c in range(4):
            raw = replay(3, c)
            scalar = replay(3, c, "python", "101", "1101")
            self.assertEqual(raw[1:], scalar[1:])

    def test_bad_inputs(self):
        for n, c in ((-1, 0), (1, -1), (2, 4)):
            with self.assertRaises(ValueError):
                install(n, c)
