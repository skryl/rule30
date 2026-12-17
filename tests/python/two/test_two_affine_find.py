"""Find layouts without providing any label assignment or affine frame."""
from dataclasses import replace
from itertools import product
import unittest

from research.two.affine import two_affine as model
from research.two.counter.two_affine_find import CHOICE, CREDIT, KEEP, emit, find, parse_program


class AffineFind(unittest.TestCase):
    def test_choice(self):
        plan = find(CHOICE, 6, (0, 1))
        self.assertIsNone(model.check(CHOICE, plan))
        for i, q, a, b in product(range(6), range(2), (0, 1, 21), (0, 1, 10**70)):
            self.assertTrue(model.test(CHOICE, plan, i, q, a, b))
        for q in range(2):
            self.assertEqual(plan[0].shape.frames[q], model.Frame(q))
            self.assertTrue(all(plan[0].enabled[q::2]))
        text = emit(CHOICE, plan, (0, 1))
        self.assertIn("theorem entry1", text)
        self.assertIn("by decide +kernel", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("sorry", text)
        short = emit(CHOICE, plan, (0, 1), short=True)
        self.assertIn("Brief.code", short)
        self.assertIn("apply Brief.correct valid", short)

    def test_impossible(self):
        for d in (1, 2, 3, 4, 5):
            self.assertIsNone(find(CHOICE, d, (0, 1)))
        self.assertIsNone(find(parse_program([["halt"]]), 1))

    def test_update_menu(self):
        program = parse_program([["incX", 0]])
        self.assertIsNone(find(program, 1, updates=(KEEP,)))
        plan = find(program, 1)
        self.assertEqual(plan[0].shape.ux, CREDIT)
        self.assertEqual(plan[0].shape.uy, KEEP)
        proof = emit(program, plan, (0,))
        self.assertIn("| _ => .incX 0", proof)
        self.assertNotIn("entry1", proof)
        with self.assertRaises(ValueError):
            emit(program, (replace(plan[0], exits=(2,)*8),), (0,))
        with self.assertRaises(ValueError):
            emit(program, plan, (1,))

    def test_parse(self):
        program = parse_program([["decY", 0, 1], ["halt"]])
        plan = find(program, 1)
        self.assertEqual(plan[0].shape.uy, model.DEBIT)
        self.assertEqual(plan[0].exits[::2], (2, 0, 2, 0))
        for bad in ([], {}, [None], [[]], [["halt", 0]], [["decY", 0]],
                    [["incX", 1]], [["incY", True]], [["other"]], [[[], 0]]):
            with self.assertRaises(ValueError):
                parse_program(bad)
        for period, entries in ((0, (0,)), (True, (0,)), (1, ()), (1, (0, 0, 1)), (1, (2,))):
            with self.assertRaises(ValueError):
                find(program, period, entries)


if __name__ == "__main__":
    unittest.main()
