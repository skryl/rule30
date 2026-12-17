"""Check both independent real input cells and their downstream effect."""
from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_growth_switch.compass_queue_flare_growth_switch import detected
from research.compass_queue.flare_twin.compass_queue_flare_twin import cut, inputs, replay, row, switches
from research.compass.tally.compass_tally import evolve
from research.forward_loom.switch.forward_loom_switch import evaluate
from research.general.rule30.rule30 import words


class TestTwin(TestCase):
    def test_light_cones(self):
        ops = "ssss"
        xs = [row(ops, b, c, through=22000) for b, c in product(range(2), repeat=2)]
        for j, ports in enumerate(([], [0], [6], [0, 6])):
            x = xs[j]
            diff = [x.start+i-cut(ops) for i, (p, q) in enumerate(zip(x.data, xs[0].data))
                    if p != q]
            self.assertEqual(diff, ports)
            self.assertEqual(replay(ops, j//2, j % 2)[2], 21772 if j == 3 else None)

    def test_header(self):
        for b, c in product(range(2), repeat=2):
            x = inputs(b, c)
            self.assertEqual(evolve(x, 32) >> 13, x >> 13)
            self.assertEqual(evolve(x, 64) >> 6, (x >> 6) ^ 1)
            self.assertEqual(evolve(x, 512), x ^ 1)
            self.assertEqual(evolve(x, 31) >> 14, int("1010100100"[::-1], 2))
            for suffix in words(4):
                age = launch(0, f"{b}{c}"+suffix)
                self.assertEqual(evolve(0x3eb886, 32*(age % 32)), x)

    def test_growth(self):
        for u in words(8):
            ops = switches(u)
            self.assertEqual(len(ops), 4*(len(u)+3))
            for b, c in product(range(2), repeat=2):
                hit = evaluate(ops, (1, 2, 0)[b+c]) == 0
                mark = detected(f"{b}{c}"+u)
                self.assertFalse(hit and not mark)
                if len(u) % 4 == 1 or (len(u) % 4 == 2 and
                                      ("1" in u[2::4]) == ("1" in u[3::4])):
                    self.assertEqual(hit, mark, (b, c, u))
