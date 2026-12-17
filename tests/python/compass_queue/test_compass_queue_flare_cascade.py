"""Exercise all eight real initial rows, their common origin and the cyclic source."""
from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_cascade.compass_queue_flare_cascade import alarm, cut, inputs, prefix, replay, row, switches
from research.compass.tally.compass_tally import evolve
from research.forward_loom.switch.forward_loom_switch import evaluate
from research.general.rule30.rule30 import Program, words

PROGRAM = Program(("100", "1", ""))


class TestCascade(TestCase):
    def test_light_cones(self):
        ops = switches("000")
        ref = row(ops, 0, 0, 0, through=44000)
        for a, b, c in product(range(2), repeat=3):
            x = row(ops, a, b, c, through=44000)
            self.assertEqual(x.start, ref.start)
            self.assertEqual((x.left, x.right), (ref.left, ref.right))
            diff = [x.start+i-cut(ops) for i, (p, q) in
                    enumerate(zip(x.data, ref.data, strict=True)) if p != q]
            self.assertEqual(diff, [i for i, active in ((0, c), (5, b), (11, a)) if active])
            self.assertEqual(replay(ops, a, b, c)[2], 43510 if b or c else None)

    def test_header(self):
        for a, b, c in product(range(2), repeat=3):
            x = inputs(a, b, c)
            self.assertEqual(evolve(x, 32) >> 35, x >> 35)
            self.assertEqual(evolve(x, 64) >> 11, (x >> 11) ^ 1)
            self.assertEqual(evolve(x, 512) >> 5, (x >> 5) ^ 1)
            self.assertEqual(evolve(x, 4096), x ^ 1)
            self.assertEqual(evolve(x, 31) >> 36, 9)
            for suffix in words(3):
                age = launch(0, f"{a}{b}{c}"+suffix)
                self.assertEqual(evolve(0xf310e6c9ff, 32*(age % 256)), x)

    def test_source(self):
        for w in words(12):
            detected = any(p == 2 and v.startswith("1")
                           for p, v in PROGRAM.states(w, 13*len(w)+12))
            self.assertEqual(alarm(w), detected, w)
            self.assertEqual(alarm(w, 2), detected, w)
            self.assertEqual(switches(w), switches("0"*min(len(w), 3)+w[3:]))
            self.assertEqual(len(switches(w)), 4*(len(w[3:])+2))

    def test_writer(self):
        for n in range(2, 61):
            pair = "100"*(n+1), "110"+"100"*n
            self.assertEqual(switches(pair[0]), switches(pair[1]))
            self.assertFalse(alarm(pair[0]))
            self.assertTrue(alarm(pair[1]))
            negative = list(PROGRAM.states(pair[0], 3))
            self.assertEqual(negative[0], negative[-1])
            positive = list(PROGRAM.states(pair[1], 6*n+14))
            self.assertEqual(next(i for i, (p, v) in enumerate(positive)
                                  if p == 2 and v.startswith("1")), 6*n+14)

    def test_writer_cones(self):
        for w, expected in [("100100100", None), ("110100100", 173926)]:
            self.assertEqual(replay(switches(w), *prefix(w))[2], expected)
