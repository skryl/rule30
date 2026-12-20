from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay.bobbin_relay_rail_twin_opposed import (
    DRAIN, KEEP, MARKS, MINUS, PULSE, _rear, _retime, alarms, bridge, drain, gate, grid, launch,
)
from research.bobbin.relay.bobbin_relay_rail_twin_stage import END, H, _prepare, program
from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.general.orbits.orbits import EXE, sample


class TestTwinOpposed(TestCase):
    def test_retime(self):
        for width, depth in product((1, 7, 13, 67), (0, 1, 7, 31)):
            word = DRAIN % (1 << width)
            self.assertEqual(_retime(word, width, depth), scans(word, width, depth))
        for a, b in product((0, 1), repeat=2):
            x = launch(a, b, 1, 1)
            cut = H+program(1, 1)[1]
            _, (frame,) = sample(x, [(2, 3, cut)])
            self.assertEqual(_rear(int(frame, 2), cut, 31, (END,)), (30+b, END))

    def test_retained_rear(self):
        west = launch(0, 0, 0)
        for a, b in product((0, 1), repeat=2):
            for k, m, r in ((1, 0, 0), (0, 1, 0), (1, 1, 1)):
                x = launch(a, b, k, m, r)
                self.assertEqual(x.left, west.left)
                self.assertEqual(x.data[:174], west.data[:174])
                i = 154*k+67+(159+a)*m+30*r
                j = b*k+30*(m-r)
                _, state = gate(x, i, j+10)
                self.assertEqual(state.contact, "100" if j else "111")
                self.assertEqual(state.plate, KEEP ^ (0 if j else 3))
                self.assertEqual(state.front, i if j else 0)
                self.assertEqual((state.rear, state.marker), (j+10, MARKS[j == 0]))

    def test_one_cell(self):
        for a, b in product((0, 1), repeat=2):
            x = launch(a, b, 1, mode="long")
            _, state = gate(x, 221, 0)
            _, trial = gate(x, 221, 0, flip=True)
            self.assertEqual(state.contact, "101" if b else "110")
            self.assertEqual(state.plate, MINUS ^ (1-b))
            self.assertEqual(state.plate, trial.plate)
            self.assertEqual(state.front, b*(220+a))
            self.assertEqual(trial.front, (1-b)*(220+a))
            self.assertEqual(alarms(x, 2)[1][0], "0" if b else "1")
            self.assertEqual(alarms(x, 2, flip=True)[1][0], "1" if b else "0")

    @skipUnless(EXE.is_file(), "long forward replay requires orbit_fast")
    def test_first_alarm(self):
        x = launch(0, 1, 1, mode="long")
        self.assertEqual(alarms(x, 221)[1], "0"*220+"1")
        y = launch(0, 0, 0, mode="long")
        self.assertEqual(alarms(y, 67, flip=True)[1], "0"*66+"1")

    def test_drain(self):
        for a, b in product((0, 1), repeat=2):
            for k, m, r in ((0, 0, 0), (2, 0, 0), (1, 1, 0)):
                x = launch(a, b, k, m, r, mode="drain")
                j = b*k+30*(m-r)
                self.assertEqual(drain(x, j+1), "0"*j+"1")
                self.assertEqual(x.left, f"{DRAIN:0268b}"[::-1])
        for mode in ("keep", "drain"):
            self.assertEqual(grid(0, 0, 0, mode=mode), launch(0, 0, 0, mode=mode))

    def test_bridge(self):
        first_row = launch(0, 0, 0, mode="bridge")
        for a, b in product((0, 1), repeat=2):
            for k, m, r in ((2, 0, 0), (1, 1, 0)):
                row = launch(a, b, k, m, r, mode="bridge")
                self.assertEqual(row.left, first_row.left)
                self.assertEqual(row.data[:708], first_row.data[:708])
                j = b*k+30*(m-r)
                _, echo, ctl = bridge(row, j+14)
                self.assertEqual(echo, ("1" if j else "0")*(j+14))
                self.assertEqual(ctl, "0"*(j+13)+("1" if j else "0"))

    def test_reference_and_limits(self):
        x = launch(0, 0, 0)
        self.assertEqual(gate(x, 0, 10, backend="python")[1], gate(x, 0, 10)[1])
        self.assertEqual(int(x.data[:174], 2), _prepare(PULSE[:2], KEEP, 174))
        for args in ((0, 0, -1), (2, 0, 1), (0, 1, 0, 1, 2)):
            with self.assertRaises(ValueError):
                launch(*args)
        for fn in (lambda: grid(1, 2, 1), lambda: gate(x, 0, 10, flip=True),
                   lambda: drain(x, 1), lambda: alarms(x, 1), lambda: gate(x, 1, 9)):
            with self.assertRaises(ValueError):
                fn()
