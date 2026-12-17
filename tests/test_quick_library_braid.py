import unittest
from itertools import product

from research.quick_library.braid import quick_library_braid as braid
from research.quick_library.pulse.quick_library_pulse import evolve


class Braid(unittest.TestCase):
    def test_extensions(self):
        self.assertEqual(braid.validate(), (5563, 18))

    def test_single_physical_bits(self):
        for stop in (False, True):
            j = 82*4-10 if stop else 0
            base = braid.row(0, ["00"]*4, stop=stop)

            def changes(other):
                self.assertEqual((base.start, base.left, base.right),
                                 (other.start, other.left, other.right))
                return [i+base.start for i, (a, b) in enumerate(zip(base.data, other.data))
                        if a != b]

            self.assertEqual(changes(braid.row(1, ["00"]*4, stop=stop)), [j+20])
            for i, (pair, distance) in product(range(4), (("10", 79), ("01", 11))):
                pairs = ["00"]*4
                pairs[i] = pair
                self.assertEqual(changes(braid.row(0, pairs, stop=stop)),
                                 [j-274*i-distance])

    def test_all_address_changes(self):
        for a, pair, other in product((0, 1), braid.PAIRS, braid.PAIRS):
            first = int(pair[a])
            second = int(other[first])
            _, controls, hits = braid.replay(a, [pair, other], stop=True)
            self.assertEqual(controls, [a, first, second])
            self.assertEqual(hits, [(395, second)])

    def test_still_reading(self):
        for a in (0, 1):
            _, controls, hits = braid.replay(a, ["10", "00", "11"], extra=5*192)
            self.assertEqual(controls, [a, 1-a, 0, 1, 0, 1, 0, 1, 0])
            self.assertEqual(hits, [])

    def test_stationary_results(self):
        for pair in braid.PAIRS:
            _, controls, hits = braid.replay(0, ["10"]+["01"]*9+[pair], stop=True)
            self.assertEqual(controls, [0]+[1]*10+[int(pair[1])])
            self.assertEqual(hits, [(2123, int(pair[1]))])

    def test_contact_across_record(self):
        for a, depth in product((0, 1), range(1, 275)):
            active = evolve((braid.launch(a) << 274) | braid.initial("10"), 11)
            t, (x, y) = braid._drive(active, a, depth)
            self.assertLess(t, 384)
            self.assertTrue((x ^ y) & 1 or bool(x) != bool(y))

    def test_actual_generated_bits(self):
        _, ray, t, drives, history = braid.contact(visits=3)
        self.assertEqual((ray, t, drives), (-7, 18, (2, 0)))
        self.assertEqual(history, [((0, 0), (1, 0)), ((1, 0), (0, 1)), ((0, 0), (1, 0))])
        for period in (6144, 24576):
            braid.contact(period, visits=2)

    def test_python_and_empty(self):
        for a in (0, 1):
            args = dict(backend="python", stop=True)
            self.assertEqual(braid.replay(a, [], **args)[2], [(11, a)])
            self.assertEqual(braid.replay(a, ["10"], **args)[2], [(203, 1-a)])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            braid.row(2, [])
        with self.assertRaises(ValueError):
            braid.replay(0, ["02"])
        with self.assertRaises(ValueError):
            braid.replay(1, [], extra=-1)
        for period in (0, 192):
            with self.assertRaises(ValueError):
                braid.contact(period)


if __name__ == "__main__":
    unittest.main()
