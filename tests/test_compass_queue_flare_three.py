"""Exercise all eight real initial rows, their common origin and the cyclic source."""
from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_three.compass_queue_flare_three import cut, inputs, replay, row, switches, value
from research.compass.tally.compass_tally import evolve
from research.forward_loom.switch.forward_loom_switch import evaluate
from research.general.rule30.rule30 import Program, words

PROGRAM = Program(("0", "1", ""))


class TestThree(TestCase):
    def test_light_cones(self):
        ops = "ssssss"
        ref = row(ops, 0, 0, 0, through=33000)
        for a, b, c in product(range(2), repeat=3):
            x = row(ops, a, b, c, through=33000)
            self.assertEqual(x.start, ref.start)
            self.assertEqual((x.left, x.right), (ref.left, ref.right))
            diff = [x.start+i-cut(ops) for i, (p, q) in
                    enumerate(zip(x.data, ref.data, strict=True)) if p != q]
            self.assertEqual(diff, [i for i, active in ((0, c), (5, b), (12, a)) if active])
            self.assertEqual(replay(ops, a, b, c)[2], 32643 if (a, b, c) == (0, 1, 0) else None)

    def test_header(self):
        for a, b, c in product(range(2), repeat=3):
            x = inputs(a, b, c)
            self.assertEqual(evolve(x, 64) >> 19, x >> 19)
            self.assertEqual(evolve(x, 128) >> 12, (x >> 12) ^ 1)
            self.assertEqual(evolve(x, 1024) >> 5, (x >> 5) ^ 1)
            self.assertEqual(evolve(x, 8192), x ^ 1)
            self.assertEqual((evolve(x, 63) >> 20) & 3, 2)
            for suffix in words(3):
                age = launch(0, f"{a}{b}{c}"+suffix)
                self.assertEqual(evolve(0x7d3a95a400, 64*(age % 256)), x)

    def test_source(self):
        for u in words(8):
            ops = switches(u)
            self.assertEqual(len(ops), 4*(len(u)+2))
            for a, b, c in product(range(2), repeat=3):
                hit = evaluate(ops, value(a, b, c)) == 0
                w = f"{a}{b}{c}"+u
                marks = [i for i, (j, s) in enumerate(PROGRAM.states(w, 100))
                         if j == 2 and s.startswith("1")]
                self.assertFalse(hit and not marks)
                if len(u) % 3 == 2 and "1" not in u[1::3]:
                    self.assertEqual(hit, bool(marks), w)
                if w[:3] == "010" and len(u) % 3 == 2 and "1" not in u[2::3]:
                    self.assertEqual(marks[0], len(w))
                    self.assertTrue(hit)
