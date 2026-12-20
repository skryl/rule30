"""Fixed-cadence arithmetic, unconditional clocking and the stationary terminal."""

import unittest

from research.general.grid_revisit import grid_revisit_clock_rail_parity as parity
from research.general.grid_revisit.grid_revisit_clock_rail_counter import PIN


class Parity(unittest.TestCase):
    def test_literal_and_tail(self):
        self.assertEqual(len({parity.literal(c) for c in parity.WORDS}), 8)
        for c in parity.WORDS:
            self.assertEqual(len(parity.literal(c)), 905)
        one = parity.initial("O", 0, "+~")
        two = parity.initial("E", 1, "+~")
        self.assertEqual(one.left, two.left)
        self.assertEqual(one.right, two.right)
        self.assertEqual(one.data[:905], parity.literal("O"))
        self.assertEqual(one.data[-22:-3], two.data[-22:-3])
        self.assertEqual(one.data[-3:], "000")
        self.assertEqual(two.data[-3:], "100")

    def test_reference(self):
        for a in range(2):
            row = parity.initial("E", a)
            _, data = parity.observe(row, 1, backend="python")
            self.assertEqual([x.number for x in data], [a, (2, 1)[a]])

    @unittest.skipUnless(parity.EXE.is_file(), "needs orbit_fast")
    def test_all_commands(self):
        program = "EO~++EOe-o."
        for a, answers in enumerate(((0, 2, 2, 3, 4, 5, 5, 7, 7, 6, 6, 6),
                                     (1, 1, 3, 2, 3, 4, 6, 6, 4, 3, 1, 1))):
            row = parity.initial(program, a)
            _, values = parity.observe(row, len(program))
            self.assertEqual(tuple(x.number for x in values), answers)
            self.assertEqual(tuple(x.even for x in values), tuple(1-k%2 for k in answers))

    @unittest.skipUnless(parity.EXE.is_file(), "needs orbit_fast")
    def test_repeating(self):
        for a in range(2):
            row = parity.initial("", a, "+")
            _, data = parity.observe(row, 48)
            self.assertEqual(tuple(x.number for x in data), tuple(range(a, a+49)))

    @unittest.skipUnless(PIN.is_file() and parity.EXE.is_file(), "needs native runners")
    def test_zero(self):
        for a in range(2):
            self.assertEqual(parity.test_zero("", a)[1], ((128359, -623), None)[a])
            self.assertEqual(parity.test_zero("~", a)[1], (None, (213154, -623))[a])


if __name__ == "__main__":
    unittest.main()
