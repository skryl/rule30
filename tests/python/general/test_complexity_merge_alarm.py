from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import merge, merge_alarm as alert
from research.general.orbits.orbits import EXE


class MergeAlarmTest(TestCase):
    def test_stencil(self):
        program = [(0, "XL"), (1, "H0X1")]
        layout = alert.compile_program(program, capped=False)
        self.assertEqual(layout.pins, (0, 0, 1, 1))
        for v in product(range(2), repeat=2):
            board = layout.panel.load(layout.commands(v))
            start = merge.install(program, v)
            # The script starts at the eastern end of the prepared strip.
            self.assertTrue(board.data.endswith(start.data))

    def test_permutations(self):
        for n in (0, 1, 6):
            self.assertEqual(alert.compile_program([(0, "X"*n)], capped=False).panel,
                             alert.alarm.station(n))

    @skipUnless(EXE.is_file() and alert.alarm.PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_acceptance(self):
        layout = alert.compile_program([(0, "0LL")])
        self.assertIsNone(layout.watch([0])[1])
        self.assertEqual(layout.watch([1])[1], layout.panel.cutoff-48)
