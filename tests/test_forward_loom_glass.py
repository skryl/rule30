import unittest

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import tap
from research.compass.tally.compass_tally import evolve
from research.forward_loom.glass.forward_loom_glass import marked, panel
from research.general.rule30.rule30 import Program, words


class GlassTest(unittest.TestCase):
    def test_sites_and_literal_pair(self):
        for rules in [("1",), ("", ""), ("0", "1"), ("1", "", "")]:
            p = Program(rules)
            m = len(rules) // 2
            q = marked(p, 3, m)
            self.assertEqual(q.slots, tuple(tap(q.clock, 3*i+1) for i in range(4)))
            self.assertTrue(all(a-b >= 3 for a, b in zip(q.slots, q.slots[1:])))
            known = set()
            for w in words(3):
                x = q.encode(w)
                self.assertNotIn(x, known)
                known.add(x)
                for i, (phase, tape) in enumerate(p.states(w, 3)):
                    if not tape:
                        break
                    n = launch(3*i, tape)-launch(0, w)
                    b = int(tape[0])
                    self.assertEqual(q.read(x, i, n), (b, b and m == phase))
                    y = evolve(int(x.data[::-1], 2), q.clock.period*n)
                    pair = y >> (q.slots[i]-1-x.start) & 3
                    self.assertEqual(pair == 3, b == 1 and m == phase)

    def test_all_boolean_choices(self):
        p = Program(("1",))
        for rule in [lambda i, b: 1, lambda i, b: 0,
                     lambda i, b: b ^ 1, lambda i, b: b]:
            q = panel(p, 2, rule)
            for i in range(3):
                for b in (0, 1):
                    n = launch(3*i, str(b))
                    self.assertEqual(q.read(q.clock.row, i, n), (b, rule(i, b)))

    def test_one_input_generates_later_literal_marker(self):
        p = Program(("1", "", ""))
        q = marked(p, 2, 1)
        x = q.encode("1")
        self.assertEqual(q.read(x, 0, 0), (1, 0))
        self.assertEqual(q.read(x, 1, 49), (1, 1))
        # Compare with ordinary fixed-coordinate evolution on the full cone.
        tick = 49*q.clock.period
        right = q.slots[1]+tick
        self.assertEqual(list(x.cone(right-1, right, tick))[-1], (1, 1))
