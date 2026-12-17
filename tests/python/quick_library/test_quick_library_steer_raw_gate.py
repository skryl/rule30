from itertools import product
import unittest

from research.quick_library.steer_raw_gate.quick_library_steer_raw_gate import gate, mount, penta, place, replay
from research.general.rule30.rule30 import Row


class Gates(unittest.TestCase):
    def test_all_instructions(self):
        for op, s, d in product(range(16), range(2), range(2)):
            with self.subTest(op=op, s=s, d=d):
                result = replay(Row(str(s)+"11000110"), 0, 0, [(op, d)])
                self.assertEqual(result[1], str(s)+str(gate(op, s, d)))
                self.assertEqual(result[2] is not None, bool(gate(op, s, d)))

    def test_two_free_pins(self):
        more = [(6, 0), (7, 1), (8, 1)]
        j = place(24)+16
        x = mount(Row("0"), 0, 0, [(6, 0)]+more)
        y = mount(Row("1"), 0, 0, [(6, 1)]+more)
        self.assertEqual([i for i in range(1, j+3) if x[i] != y[i]], [j-2, j])

    def test_interventions(self):
        seed = Row("10101101", 0, "10", "0011")
        ops = [(6, 0)]*7
        baseline = replay(seed, 16, -3, ops)
        for changes in ([(0, "s"), (3, "d"), (6, "d")], [(1, "s"), (1, "d")]):
            altered = replay(seed, 16, -3, ops, edits=changes)
            self.assertEqual(altered[2] == baseline[2], len(changes) % 2 == 0)
        with self.assertRaises(ValueError):
            replay(seed, 16, 0, ops, edits=[(0, "d")]*2)

    def test_triple(self):
        for b, c in product(range(2), repeat=2):
            changes = [(i, "d") for i, d in enumerate((b, c)) if d]
            result = replay(Row("1"), 31, 5, [(8, 0)]*2, edits=changes)
            self.assertEqual(result[2], 3372 if b and c else None)

    def test_all_ops_on_one_run(self):
        seed = Row("1100110")
        ops = [(o, o % 2) for o in range(16)]
        self.assertEqual(len(replay(seed, 3, 2, ops)[1]), 17)

    def test_source(self):
        for b in [0, 1]:
            result = penta(0, b, [(8, 1), (6, 1), (6, 1)])
            self.assertEqual(result[1:], ("0010", None) if b else ("1101", 462655))
