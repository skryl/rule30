from itertools import product
from unittest import TestCase

from research.double.live_mux import double_live_mux as mux
from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_triple.double_live_triple import example
from research.general.orbits.orbits import sample


class MuxTest(TestCase):
    def test_every_boolean_table(self):
        for values in product("01", repeat=4):
            wiring = mux.synth(*values)
            for x, y in product((False, True), repeat=2):
                self.assertEqual(wiring.read(x, y).out(), values[int(x)+2*int(y)] == "1")

    def test_four_pin_gate(self):
        for pins in product((False, True), repeat=4):
            cell = mux.Cell(*pins)
            cells = [cell, mux.Cell(False, True, True, True)]
            row = mux.seed(cells)
            _, raw = sample(row, [(90, 4, 1), (95, 3, 1), (191, 3, 1)], "python")
            self.assertEqual(raw, [str(int(not (cell.x and cell.y))),
                                   str(int(cell.out())), "1"])
            for k, phase in enumerate((86, 82, 90, 92)):
                edited = list(pins)
                edited[k] = not edited[k]
                other = mux.seed([mux.Cell(*edited), cells[1]])
                windows = [(t, -20, 41) for t in (93, 95, 191)]
                _, expected = sample(other, windows, "python")
                _, actual = sample(row, windows, "python", flip=(phase, 1))
                self.assertEqual(expected, actual)

    def test_single_tap_branch(self):
        visits = mux.replay(example(), 1, State(0, 0, 1))
        self.assertEqual([(t, v.edge()) for t, v in visits], [(0, (0, 0)), (55296, None)])
        self.assertTrue(visits[-1][1].halt)

    def test_joint_xor_halt(self):
        tables = tuple((Instruction(op),) for op in ("incX", "halt", "halt", "incY"))
        for x, y in product(range(2), repeat=2):
            state = State(0, x, y)
            row = mux.install(tables, 0, state)
            n = len(mux.layout(tables, 0, state))
            visits = mux.observe(1, row, n, "python")
            self.assertEqual(visits[0][1].halt, bool(x ^ y))

    def test_active_and_silent_edits(self):
        normal = mux.switch()
        self.assertEqual(normal, mux.switch("no"))
        self.assertEqual([(t, v.pc) for t, v in normal], [(0, 0), (875520, 2), (1579584, 1)])
        self.assertEqual(normal[-1][1][1:4], (False, False, True))
        for pin in ("x", "y", "yes"):
            changed = mux.switch(pin)
            self.assertEqual([(t, v.pc) for t, v in changed],
                             [(0, 0), (882816, 0), (1641600, 0)])
            self.assertEqual(changed[-1][1][1:4], (True, True, False))
            self.assertFalse(any(e.halt for _, e in changed))
