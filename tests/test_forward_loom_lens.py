import unittest

from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.forward_loom.glass.forward_loom_glass import panel
from research.forward_loom.lens.forward_loom_lens import calibrate, options, rates
from research.forward_loom.ratio.forward_loom_ratio import plan
from research.general.rule30.rule30 import Program


class LensTest(unittest.TestCase):
    def test_dilate_and_keep_generated_heads(self):
        # Both words reach the same generated marked command at distinct ages.
        p = Program(("", "1", "", ""))
        q = panel(p, 2, lambda i, b: i != 2)
        gap = launch(0, "11") - launch(0, "01")
        m = calibrate(q, 2, "1", gap)
        self.assertEqual(m, 65)
        self.assertEqual(q.slots, (-2, -11, -17))

        def pair(x, i):
            return x >> (q.slots[i]-1-q.clock.row.start) & 3

        for speed in rates(2, gap):
            unit = q.clock.period*speed
            for word in ["01", "11"]:
                entry = launch(0, word)
                x = evolve(int(q.clock.row.data[::-1], 2), unit*entry)
                for i, (phase, tape) in enumerate(p.states(word, 2)):
                    age = launch(3*i, tape)-entry
                    z = pair(evolve(x, unit*age), i)
                    self.assertEqual(z >> 1, int(tape[0]))
                    self.assertEqual(z == 2, phase == 2 and tape[0] == "1")
                # At the first word's strobe the second head cell is rejected.
                observed = pair(evolve(x, unit*395), 2)
                self.assertEqual(observed >> 1, word == "01" or speed == 1)

    def test_sparse_lengths(self):
        for u in range(1, 30):
            p = plan(56*u+28)
            a, b = options(p.length)
            self.assertEqual(a[0], 1)
            self.assertEqual((b[0]-1)*p.gap >> (3*p.index+1), 262143*((1 << (42*u))-1))
            self.assertEqual(b[0] % 16, 1)
            self.assertEqual(a[1]*b[0], b[1])
            for _, t, r, relay, report in [a, b]:
                self.assertLess(t, r)
                self.assertLess(r, relay)
                self.assertEqual(relay+612, report)

    def test_invalid(self):
        for args in [(-1, 1), (1, 0), (2, 64)]:
            with self.assertRaises(ValueError):
                rates(*args)
