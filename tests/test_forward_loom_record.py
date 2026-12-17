import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import score
from research.forward_loom.phase.forward_loom_phase import GAP, PERIOD, age, boundary
from research.forward_loom.record.forward_loom_record import geometry, schedule
from research.general.sparse_tag.sparse_tag import PROGRAM, source, write


class RecordTest(unittest.TestCase):
    def test_generated(self):
        for n in range(6):
            for word in product("UD", repeat=n):
                xs = "".join(word)
                script, tick, p, end = geometry(xs, 0)
                self.assertLess(tick, p)
                self.assertLess(p, end)
                self.assertEqual(tick, PERIOD * schedule(xs+"E"))
                _, other, q, last = geometry(xs, 1)
                self.assertEqual((other, p-q, end-last), (tick, 288, 954))
                for bit, tag in enumerate("DE"):
                    raw = write(tag+xs+"E")
                    turns = len(raw)
                    path = list(PROGRAM.states(raw, turns+3))
                    expected = source(raw).mark
                    self.assertEqual(score(script, bit) != 2*n, expected is not None)
                    sample = launch(0, raw) + tick//PERIOD
                    self.assertEqual(boundary(sample), bool(bit))
                    if bit:
                        self.assertEqual(sample, launch(3*(turns+3), path[-1][1]))
                        self.assertEqual(expected, turns+3)
                    else:
                        self.assertEqual(path[-3][0], 1)
                        self.assertTrue(path[-3][1].startswith("1"))
                        self.assertLess(launch(3*(turns+1), path[-3][1]), sample)
                        self.assertLess(sample, launch(3*(turns+2), path[-2][1]))
                        self.assertEqual(launch(0, write("E"+xs+"E"))-launch(0, raw), GAP)

    def test_length_only(self):
        for m, n in product(range(6), repeat=2):
            xs = "U"*(m+1)+"D"+"U"*n
            word, _, _, _ = geometry(xs, 0)
            if m == n:
                self.assertEqual(schedule(xs+"E"), age(14*(len(xs)+2)))
            for bit in (0, 1):
                self.assertEqual(score(word, bit) != 2*len(xs), m != n or bool(bit))

    def test_bad_inputs(self):
        for xs, polarity in [("E", 0), ("", 2)]:
            with self.assertRaises(ValueError):
                geometry(xs, polarity)
        with self.assertRaises(ValueError):
            schedule("T")
