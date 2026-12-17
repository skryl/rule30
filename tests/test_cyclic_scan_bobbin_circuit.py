import itertools
import unittest

from research.cyclic.scan_bobbin_circuit import cyclic_scan_bobbin_circuit as c
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan


class BobbinCircuitTests(unittest.TestCase):
    def test_neutral_delays(self):
        for n in range(5):
            pins = c.fixed(n, '01234')
            word = c.draw(pins, {})
            self.assertEqual(len(pins), 3 + 2*c.span(n))
            trace = list(c.generations(word, n))
            self.assertTrue(all(s.state.write == 0 for s in trace))
            self.assertEqual(trace[-1].state.ones, (0, 1, 2, 3, 4))

    def test_three_generations(self):
        for a, b in itertools.product((False, True), repeat=2):
            for op in (c.both, c.neither):
                g = op('a', 'b')
                pins = c.layout(g, 1)
                self.assertEqual(len(pins), 40 if op == c.both else 55)
                rows = list(c.generations(c.draw(pins, {'a': a, 'b': b}), 3))
                self.assertTrue(all(s.state.write == 0 for s in rows))
                x, y = (a, b) if op == c.both else (not a, not b)
                affine = ((3, 1, 1) + (3 if x else 1,)*3 +
                          (3, 2+x+y, (3+3*x+2*y) % 5, x, x, 3*x, 3*x, 3, 3))
                self.assertEqual(rows[1].state.ones, affine)
                self.assertEqual(rows[2].state.ones, (3, 3, 2, 3, 3, 3)
                                 if x and y else (3,)*(5 if x else 10))
                self.assertEqual(rows[3].state.ones, (3,) if x and y else ())

    def test_generated_input_to_next_gate_and_verdict(self):
        g = c.neither(c.both('a', 'b'), c.neither('a', 'b'))
        board = c.probe(g)
        self.assertEqual(len(board), c.cost(g, 2)+1)
        for a, b in itertools.product((False, True), repeat=2):
            rows = list(c.generations(c.draw(board, {'a': a, 'b': b}), 12))
            outer = c.NEITHER.replace('A', '3' if a and b else '')
            outer = outer.replace('B', '' if a or b else '3')
            self.assertEqual(rows[3].state, State(0, tuple(map(int, outer+'0'))))
            self.assertEqual(rows[6].state, State(0, (3, 0) if a != b else (0,)))
            if a != b:
                self.assertFalse(rows[10].tape)
            else:
                self.assertTrue(all(x.state == State(0, (0,)) for x in rows[6:]))

    def test_all_positions_and_trailing_cursors(self):
        self.assertEqual(c.compile_list([]), ())
        for n in range(1, 11):
            pins = c.compile_list(['x']*n)
            self.assertEqual(5*len(pins), c.input_size(['x']*n))
            for x in (False, True):
                rows = list(c.generations(c.draw(pins, {'x': x}), 3))
                self.assertEqual(rows[-1].state, scan(0, str(int(x))*n))

    def test_mixed_raw_continuation(self):
        gates = [c.both('a', 'b'), c.neither('a', 'b'), 'a', 'b', True, False]
        self.assertEqual(c.input_size(gates), 701180)
        expected = [('010010', 998270), ('000110', 1005370),
                    ('001010', 1005770), ('101110', 1013070)]
        for a, b in itertools.product((False, True), repeat=2):
            target, launch, after = c.replay(gates, {'a': a, 'b': b}, 1000)
            self.assertEqual((target, launch.time), expected[2*a+b])
            self.assertEqual(after.time, launch.time+91)

    def test_timer_adapter(self):
        for n in (0, 1):
            for b in (False, True):
                residues = c.adapt(n, '00000' if b else '')
                rows = list(c.generations(c.draw(c.on_wire(residues), {}), n+8))
                self.assertTrue(all(s.state.write == 0 for s in rows))
                self.assertEqual(rows[-1].state.ones, (3,) if b else ())


if __name__ == '__main__':
    unittest.main()
