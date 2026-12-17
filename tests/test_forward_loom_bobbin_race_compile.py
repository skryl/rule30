import itertools
import unittest

from research.cyclic.scan_bobbin_circuit.cyclic_scan_bobbin_circuit import (
    adapt, both, generations, neither, on_wire, route, value,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.forward_loom_bobbin.race.forward_loom_bobbin_race import lift, pack, race
from research.forward_loom_bobbin.race_compile.forward_loom_bobbin_race_compile import Le, Words, example, execute


class IntegerCircuitTests(unittest.TestCase):
    def test_shared_binary_substrings(self):
        graph = Words()
        for x in ('0', '1', '101', '1001', '11001'):
            for y in ('', '0', '10', '00101'):
                # The same node occurs under several different command phases.
                u = graph.literal(x)
                v = graph.literal(y)
                root = graph.join([u, u, v, u, v, v])
                word = x+x+y+x+y+y
                for n, snapshot in enumerate(generations(word, 6)):
                    result, t = graph.advance(root, n)
                    self.assertEqual((t, graph.text(result)), tuple(snapshot))
                    self.assertEqual(graph.state(result, t), snapshot.state)

    def test_compiler_substitutions(self):
        g = Words()
        for i, j in itertools.product(range(2), repeat=2):
            self.assertEqual(g.text(g.race(i, j), 30000), race(i, j))
        for k in range(3):
            self.assertEqual(g.text(g.lift(k, '01234')), lift(k, '01234'))
            self.assertEqual(g.text(g.adapt(k, 0), 1000000), adapt(k, '0'))
            for r in range(5):
                pin = g.direct(k, r, 3)
                word = ''.join(str(d) for d, _ in route(k, r, on_wire('3')))
                self.assertEqual(g.text(pin), word)
        self.assertEqual(g.text(g.pack(g.literal('01234'))), pack('01234'))

    def test_all_residues(self):
        for i, j in ((0, 0), (0, 1), (1, 0)):
            g = Words()
            bound = 1
            pins = [g.pin(bound, {'x': i, 'y': j}, r, Le('x', 'y')) for r in range(5)]
            tape = g.pack(g.join(pins))
            end, t = g.advance(tape, 2*bound+17)
            self.assertEqual(g.state(end, t), scan(0, '11111' if i <= j else '00000'))
        with self.assertRaises(ValueError):
            Words().setup(0, {'x': 0, 'y': 1}, example())

    def test_example(self):
        cases = [
            (0, 1, 2441088497409155271, 5878954798063019595, '00001'),
            (1, 0, 2441088324652355271, 5878954381944927695, '01000'),
        ]
        for x, y, size, t, target in cases:
            width, command, state, then, output = execute(1, {'x': x, 'y': y}, example())
            self.assertEqual((width, command, state), (size, t, scan(0, target)))
            self.assertEqual(then, t+75)
            self.assertEqual(output, list(generations(target, 1))[-1].tape)

    def test_arbitrary_words(self):
        a, b = Le('x', 'y'), Le('y', 'z')
        programs = [[], [True], [a, False], [both(a, b), neither(a, b), a, b]]
        for i, j, k in ((1, 2, 1), (2, 1, 0), (0, 1, 2)):
            for gs in programs:
                sigma = {'x': i, 'y': j, 'z': k}
                bits = {a: i <= j, b: j <= k}
                target = ''.join(str(int(value(f, bits))) for f in gs)
                _, _, state, t1, w = execute(2, sigma, gs)
                self.assertEqual(state, scan(0, target))
                self.assertEqual(t1 % 5, len(target) % 5)
                self.assertEqual(w, list(generations(target, 1))[-1].tape)
