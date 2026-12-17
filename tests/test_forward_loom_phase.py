import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import raw_origin, upper
from research.forward_loom.duel.forward_loom_duel import schedule
from research.forward_loom.phase.forward_loom_phase import GAP, PERIOD, age, boundary, shift
from research.general.sparse_tag.sparse_tag import PROGRAM
from research.general.rule30.rule30 import Program


class PhaseTest(unittest.TestCase):
    def test_reference(self):
        q = raw_origin(Program(("1", "")))
        for k in range(4, 9):
            rank = launch(k-1, "1")
            for delta, polarity in product((1, 2, 3, 13, GAP), (0, 1)):
                h = shift(q, k, rank, delta, polarity)
                self.assertEqual(upper(q, k, h+rank) & 1, polarity)
                self.assertEqual(upper(q, k, h+rank-delta) & 1, 1-polarity)

    def test_calibration(self):
        for m, n in product(range(7), repeat=2):
            a = schedule(m, n, 0)
            b = schedule(m, n, 1)
            self.assertEqual(launch(0, b.word)-launch(0, a.word), GAP)
            z = age(len(b.word))
            for bit, plan in enumerate((a, b)):
                rank = launch(0, plan.word)+z
                chosen = m == (m+n)//2 and bit == 1
                self.assertEqual(boundary(rank), chosen)
                if chosen:
                    self.assertEqual(z*PERIOD, plan.contact)
                    self.assertEqual(rank, launch(plan.address, plan.payload))

    def test_rejection(self):
        for m in range(10):
            plan = schedule(m, m, 0)
            n = len(plan.word)
            path = list(PROGRAM.states(plan.word, n+2))
            self.assertEqual(path[n+1][0], 1)
            self.assertTrue(path[n+1][1].startswith("1"))
            sample = launch(0, plan.word)+age(n)
            self.assertLess(launch(3*(n+1), path[n+1][1]), sample)
            self.assertLess(sample, launch(3*(n+2), path[n+2][1]))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            age(55)
        with self.assertRaises(ValueError):
            shift(None, 3, 0, GAP, 0)
