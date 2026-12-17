import itertools
import unittest

from research.drum.east_dual.drum_east_dual import install, replay


class DrumEastDualTests(unittest.TestCase):
    def test_independent_sites(self):
        for direct, i, j, stop in ((False, 209, 506, 638), (True, -1, 544, 628)):
            origin = install(0, 0, direct=direct)
            self.assertEqual(origin.start+len(origin.data), stop)
            for a, b in itertools.product(range(2), repeat=2):
                row = install(a, b, direct=direct)
                self.assertEqual(origin.start, row.start)
                self.assertEqual((row[i], row[j]), (a, b))
                self.assertFalse(any(row[k] != origin[k] for k in range(row.start, stop)
                                     if k not in (i, j)))

    def test_two_pickups(self):
        for m, a, b in itertools.product(range(2), repeat=3):
            _, first, second, (ordinary, changed) = replay(a, b, m)
            self.assertEqual(first, (2730+780*m, -1261-360*m))
            self.assertEqual(second, (4407+780*m, -2035-360*m))
            self.assertEqual(ordinary, ((1, a | b),)*2)
            self.assertEqual(changed, ((1, 1-a),)*2)

    def test_standalone_or(self):
        for a, b in itertools.product(range(2), repeat=2):
            _, first, second, (ordinary, changed) = replay(a, b, direct=True)
            self.assertEqual((first, second), ((0, -1), (1677, -775)))
            self.assertEqual(ordinary, ((1, a | b),)*2)
            self.assertEqual(changed, ((1, (1-a) | b),)*2)

    def test_tails_and_backend(self):
        args = (0, 1, 0, ((1, 1), (0, 0)))
        self.assertEqual(replay(*args)[1:], replay(*args, "python", "110", "0101")[1:])

    def test_invalid_inputs(self):
        for a, b, delay in ((0, 1, -1), (1, 2, 0), (2, 0, 1)):
            with self.assertRaises(ValueError):
                install(a, b, delay)
        with self.assertRaises(ValueError):
            install(0, 0, 2, direct=True)
