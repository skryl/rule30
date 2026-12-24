import unittest

from research.coupler.stripe_select import coupler_stripe_select as simple
from research.coupler.stripe_select.coupler_stripe_select_code import inverse, prepare, replay
from research.general.orbits.orbits import EXE


class SelectCodeTests(unittest.TestCase):
    def test_passive_inverse(self):
        for width in range(1, 17):
            z = 24523 % (1 << width)
            self.assertEqual(inverse(z, width, 12), simple.inverse(z, width, 12))
        records = [(0, 1), (1, 0), (0, 0), (1, 0)]
        self.assertEqual(prepare([(64, *pair, 1) for pair in records]), simple.prepare(records))

    def test_variable(self):
        program = [(128, 1, 0, 1), (64, 1, 1, 0), (192, 0, 1, 1)]
        _, time, values = replay(program, 1, "python")
        self.assertEqual(time, 384)
        self.assertEqual(values, ("0100000", "1111000", "1111011"))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the history example")
    def test_two_visible_results(self):
        program = [(64, 1, 0, 1), (19264, 1, 1, 1)]
        for b, pair in enumerate((("1111011", "0100011"), ("0100000", "0111000"))):
            _, time, values = replay(program, b, history=True)
            self.assertEqual((time, values), (19328, pair))

    def test_bad_delay(self):
        with self.assertRaises(ValueError):
            prepare([(62, 1, 1, 1)])
