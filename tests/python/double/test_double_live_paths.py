from itertools import product
from unittest import TestCase

from research.double.live_paths import double_live_paths as d
from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_feedback.cross.two_feedback_cross import cost


class PathsTest(TestCase):
    def test_exhaustive_uniqueness_and_steering(self):
        tables = ((I("incX", 1), I("decX", 2, 1), I("halt")),
                  (I("decY", 1, 2), I("incY"), I("halt")),
                  (I("decX", 0, 1), I("halt")))
        h = 2
        for p in tables:
            paths = list(d.paths(len(p), h))
            for pc, x, y in product(range(len(p)), range(2), range(2)):
                state = State(pc, x, y)
                stopped = p[state.step(p).step(p).pc].kind == "halt"
                # Only one history passes all the edge checks.
                passing = []
                for k, w in enumerate(paths):
                    clause = list(d.draft(pc, w))
                    self.assertEqual(len(clause), 2*h+1)
                    if all(d.read(p, x, y, a) for a in clause[:-1]):
                        passing.append(k)
                        self.assertEqual(d.read(p, x, y, clause[-1]), stopped)
                self.assertEqual(len(passing), 1)
                word = tuple(d.commands(p, state, h))
                self.assertEqual(cost(word), d.duration(len(p), h))
                self.assertEqual(d.evaluate(word), 0 if stopped else 2)
                start = (8*h+7)*passing[0]
                for j in range(2*h+2):
                    edited = d.evaluate(word, flip=start+4*j)
                    self.assertEqual(edited, 0 if j == 2*h+1 and not stopped else 2)

    def test_raw_rule30_latch_at_both_outcomes(self):
        for op in ("halt", "incX"):
            row = d.install((I(op),), State(0, 2, 7), 0)
            point = d.boundary(row, 0, 0, 1)
            expected = op == "halt"
            self.assertEqual(d.probe(row, point), (int(not expected), expected))
            self.assertEqual(d.probe(row, point, flip=True), (int(not expected), not expected))

    def test_fixed_dimensions_and_one_literal(self):
        for h in range(3):
            g = d.uniform_geometry(2, h)
            k = 15+(85720+42)*d.duration(2, h)
            self.assertEqual(g, (-66*k, 72*k+102, 13*k+4))
        p = (I("decX", 0, 1), I("halt"))
        words = [tuple(d.commands(p, State(0, x, 0), 1)) for x in (0, 1)]
        edits = [i for i, (a, b) in enumerate(zip(*words)) if a != b]
        self.assertEqual(edits, [14*k+5 for k in (4, 5, 6, 7)])
