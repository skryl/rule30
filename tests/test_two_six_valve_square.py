from itertools import product
from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial, step
from research.two_six.valve_dual.two_six_valve_dual import boot, command, trace
from research.two_six.valve_loader.two_six_valve_loader import receive
from research.two_six.valve_square.two_six_valve_square import (
    RESPONSES, compile_row, fixture, latch, program, settle, symbols, word,
)


def value(ds):
    return sum(d*6**j for j, d in enumerate(ds))


class SixValveSquareTest(TestCase):
    def test_four_responses(self):
        for x, y in product(range(2), repeat=2):
            self.assertEqual(RESPONSES[2*x+y], symbols(x, y))
        for x, y in product(range(8), repeat=2):
            self.assertEqual(value(word(2*x, 2*y)), 5*4**x*9**y)
            self.assertEqual(symbols(x, y)[0], (x == 0)+4*(y > 0))

    def test_two_copies(self):
        p = (("decX", 0, 1), ("decY", 3, 4), ("incX", 2), ("incY", 0), ("halt",))
        compiled = program(p)
        for pc, x, y in product(range(5), range(5), range(5)):
            state = State(pc, x, y)
            q, ds = step(p, initial(p, state))
            b = step(compiled, (pc, word(2*x, 2*y)))
            r, out = step(compiled, b)
            self.assertEqual((q, 5*value(ds)**2), (r, value(out)))
            self.assertEqual(len(out), 2*x+2*y+3)
            got = receive(compile_row(p, state, cells=320))
            self.assertEqual((got.pc, got.table, got.digits), (pc, compiled, 2*x+2*y+1))

    def test_real_loader(self):
        p = (("decX", 0, 0),)
        _, u = boot(compile_row(p, State(0, 0, 0)))
        self.assertEqual((u.table, u.command, u.port.now), (program(p), (1, "stay"), 5819086))
        self.assertEqual(u.operands(trace(u.port), 0)[0], 1)

    def test_recovery_trajectory(self):
        for axis, mode, elapsed in [("X", "half", 10110976), ("Y", "third", 13746176)]:
            p, base, pulse = fixture(axis)
            i = base if axis == "X" else base+2
            orig = pulse.send(i, False)
            edited, payload = latch(pulse, base, axis)
            self.assertEqual(command(trace(orig), p, 0, base), (0, "stay"))
            self.assertEqual(command(trace(edited), p, 0, base), (0, mode))
            result = settle(edited, base, axis, payload)
            self.assertEqual(result.symbols, symbols(axis == "X", axis == "Y"))
            self.assertEqual((result.protected, result.port.now), (i+1, elapsed))
            self.assertEqual(command(trace(result.port), p, 0, base), (0, mode))
            self.assertEqual(result.port.taps[:i+1], edited.taps[:i+1])
            for j in range(i+1):
                self.assertEqual(trace(result.port).raw(j), trace(edited).raw(j))
