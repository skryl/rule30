from itertools import product
from unittest import TestCase

from research.penta.splice_bell.penta_splice_bell import install
from research.penta.splice_signal.penta_splice_signal import action, before, layout, replay, table, western
from research.two.five_maps.two_five_maps import compile_map, execute


class SpliceSignalTests(TestCase):
    def test_all_truth_tables(self):
        for mask, p, b, c in product(range(16), range(2), range(2), (0, 1, None)):
            target = None
            if c is not None and not ((mask >> (2*p+c)) & 1):
                target = c if p else 1-c
            code = compile_map(action(mask, p, b))
            state = 4 if c is None else 2+c
            self.assertEqual(execute(code, state), before(b, target))

    def test_single_input_pin(self):
        program = [(1, 0)]
        self.assertEqual(table(program), ("", "01"))
        tape = western(program)
        x, y = (install(tape, d) for d in range(2))
        self.assertEqual(x.data[:-1], y.data[:-1])
        self.assertNotEqual(x.data[-1], y.data[-1])
        self.assertEqual(layout(1)[0]+7, 13+len(x.data)-1)
        for d, edit in product((0, 1), (None, 0)):
            r = replay(program, tape, d, edit=edit, east="100011"*9)
            hit = d ^ (edit == 0)
            self.assertEqual(r.empty_step, 2 if hit else None)
            self.assertEqual(r.first_pair, 34689 if hit else None)

    def test_retry(self):
        program = [(0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (1, 0)]
        tape = western(program)
        a, b = (replay(program, tape, 0, edit=i) for i in (None, 5))
        self.assertEqual(a.wires[2::3], [0, 1, None, None])
        self.assertEqual(b.wires[2::3], [0, 0, 0, 1])
        self.assertEqual((a.empty_step, b.empty_step), (12, 24))
        self.assertEqual((a.first_pair, b.first_pair), (161387, 161387))
        with self.assertRaises(ValueError):
            replay(program, tape, 0, edit=6, full=False)

    def test_reserve(self):
        short = [(1, 0), (0, 0)]
        a = replay(short, western(short), 0, edit=1)
        b = replay(2*short, western(2*short), 0, edit=1)
        self.assertIsNone(a.empty_step)
        self.assertEqual(b.states[:5], [0, 0, 0, 0, 1])
        self.assertEqual(b.empty_step, 10)
        self.assertEqual(b.first_pair, 110479)

    def test_complemented_operand(self):
        program = [(0, 1), (1, 0)]
        tape = western(program, test=1)
        self.assertIsNone(replay(program, tape, 0, test=1).empty_step)
        self.assertEqual(replay(program, tape, 0, test=1, edit=0).empty_step, 2)
