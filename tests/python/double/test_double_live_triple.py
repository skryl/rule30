from itertools import product
from unittest import TestCase

from research.double.live_triple import double_live_triple as triple
from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import sample


class TripleTest(TestCase):
    def test_each_pin_and_intervention(self):
        windows = [(t, 1, 1) for t in (46, 50, 52, 55)]
        for p, x, y in product((False, True), repeat=3):
            pins = [str(int(b))+"110" for b in (p, x, y)]
            row = triple.seed(*pins)
            _, raw = sample(row, windows, "python")
            truth = (not p, (not p) ^ x, (not p) ^ x ^ y, p and x and y)
            self.assertEqual(raw, [str(int(b)) for b in truth])
            for index, t in enumerate((46, 50, 52)):
                edited = pins.copy()
                edited[index] = str(int(pins[index][0] == "0"))+pins[index][1:]
                probes = [(k, -32, 65) for k in (53, 55, 119, 183)]
                _, expected = sample(triple.seed(*edited), probes, "python")
                _, actual = sample(row, probes, "python", flip=(t, 1))
                self.assertEqual(expected, actual)

    def test_live_simultaneous_step(self):
        visits = triple.replay(triple.example(), 1, State(0, 0, 1))
        self.assertEqual([(t, v.edge()) for t, v in visits], [(0, (0, 0)), (147456, None)])
        self.assertTrue(visits[1][1].halt)

    def test_all_pairs_from_one_program(self):
        p = triple.example()
        for x, y in product(range(2), repeat=2):
            visits = triple.replay(p, 0, State(0, x, y), backend="python")
            self.assertEqual(visits[0][1].halt, bool(x and y))

    def test_independent_trains_and_longer_routes(self):
        controls = ((I("incX", 1), I("incY", 1)),
                    (I("incY", 0), I("incY", 1)),
                    (I("incX", 0), I("decY", 0, 1)),
                    (I("decX", 1, 0), I("halt")))
        for x, y in ((1, 0), (0, 1), (0, 0), (8, 7)):
            initial = State(0, x, y)
            p, a, b = triple.trains(controls, 3, initial)
            self.assertEqual(p, triple.program(controls, 3, 0))
            self.assertEqual(a, triple.operand(2, 3, 0, x, False))
            self.assertEqual(b, triple.operand(2, 3, 0, y, True))
            # Check longer reflected geometry separately with arithmetic gates.
            visits = triple.route(2, (u == v == w == "1" for u, v, w in zip(p, a, b)))
            self.assertEqual(len(visits), 4)
            state = initial
            for _, packet in visits:
                q, r, s = state
                table = controls[int(r > 0)+2*int(s > 0)]
                self.assertEqual(packet[:4], (q, r > 0, s > 0, table[q].kind == "halt"))
                state = state.step(table)

    def test_invalid_program(self):
        with self.assertRaises(ValueError):
            triple.program(((I("halt"),),), 1, 0)
        with self.assertRaises(ValueError):
            triple.seed("0", "11", "0")

    def test_three_independent_controls_reverse_both_tests_and_halt(self):
        ordinary = triple.switch()
        self.assertEqual([v.pc for _, v in ordinary], [0, 2, 1])
        self.assertEqual(ordinary[-1][1][1:4], (False, False, True))
        for pin in ("permit", "left", "right"):
            edited = triple.switch(pin)
            self.assertEqual([v.pc for _, v in edited], [0, 0, 0])
            self.assertEqual(edited[-1][1][1:4], (True, True, False))
            self.assertFalse(any(v.halt for _, v in edited))
