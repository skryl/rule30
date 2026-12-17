from itertools import product
from unittest import TestCase

from research.copper.oboe.copper_oboe import guard, initial, observe
from research.two_ray.overview.two_ray import State


class TestOboe(TestCase):
    examples = (
        ((("halt",),), State(0, 0, 0)),
        ((("incX", 0),), State(0, 2, 3)),
        ((("incY", 1), ("decX", 0, 2), ("halt",)), State(1, 4, 0)),
        ((("incX", 2), ("decY", 0, 1), ("decX", 1, 2)), State(2, 1, 3)),
    )

    def test_source(self):
        for (program, state), r in product(self.examples, (0, 1, 2, 17)):
            guarded = guard(program, state)
            hot, cold = (initial(state, r, b) for b in (True, False))
            for _ in range(2*r+1):
                self.assertNotEqual(2, hot.pc)
                hot, cold = hot.step(guarded), cold.step(guarded)
            self.assertEqual(hot.pc, 2)
            for _ in range(1 + state.y):
                cold = cold.step(guarded)
            target = state
            for _ in range(32):
                self.assertEqual(cold, State(target.pc + state.y + 3, target.x, target.y))
                cold, target = cold.step(guarded), target.step(program)

    def test_projected_head(self):
        for (program, state), r in product(self.examples, (0, 2, 11)):
            hot, cold = (observe(program, state, r, b) for b in (True, False))
            self.assertEqual(hot[:-1], cold[:-1])
            self.assertEqual((hot.head, cold.head), (1, 0))
            self.assertEqual(hot.command % 8, 5)
            self.assertGreaterEqual(hot.command, 8*hot.bits+3)
