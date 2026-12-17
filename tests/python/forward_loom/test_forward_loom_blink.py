import unittest

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.blink.forward_loom_blink import geometry, inlet, sample, signed, unary
from research.forward_loom.weave.forward_loom_weave import step
from research.general.rule30.rule30 import Program, words


class BlinkTest(unittest.TestCase):
    def test_both_polarities(self):
        for rules in [("1",), ("", ""), ("0", "1"), ("1", "", "")]:
            p = Program(rules)
            phase = len(rules)//2
            q = signed(p, 3, phase)
            for w in words(3):
                x = q.encode(w)
                for i, (j, tape) in enumerate(p.states(w, 3)):
                    if not tape:
                        break
                    t = launch(3*i, tape)-launch(0, w)
                    b, left, right = sample(q, x, i, t)
                    self.assertEqual(b, int(tape[0]))
                    self.assertEqual(left != right, bool(b))
                    self.assertEqual((left, right) == (1, 0), bool(b and j == phase))
                    self.assertEqual((left, right) == (0, 1), bool(b and j != phase))

    def test_each_unary_function(self):
        p = Program(("1", "", ""))
        for mask in range(4):
            def f(i, b):
                return (mask >> b & 1) ^ (i % 2)
            q, lag = unary(p, 2, f)
            for i in range(3):
                for b in [0, 1]:
                    z = sample(q, q.clock.row, i, launch(3*i, str(b)))
                    self.assertEqual(z[1+lag[i]], f(i, b))

    def test_generated_mark_and_single_cell_veto(self):
        p = Program(("1", "", ""))
        q = signed(p, 1, 1)
        age = launch(3, "1")-launch(0, "1")
        tick = q.clock.period*age
        self.assertEqual(tick, 98)
        x = inlet(q, "1", age)
        self.assertEqual(sample(q, x, 0, 0), (1, 0, 1))
        self.assertEqual(sample(q, x, 1, age), (1, 1, 0))
        r = q.slots[1]+tick
        self.assertEqual(list(x.cone(r-2, r, tick))[-1], (1, 0, 1))
        self.assertEqual(list(x.cone(r-1, r-1, tick+1))[-1], (0,))
        for suffix in range(256):
            high = 5 | (suffix << 3)
            low = high ^ 4
            self.assertEqual(step(high) & 1, 0)
            self.assertEqual(step(low) & 1, 1)
            self.assertEqual((step(low) ^ 1) & 1, 0)

    def test_guard_geometry(self):
        for t in range(50):
            r = 2*(t+1)+1
            pin = 1165+24732*r
            stop = 1085+80163*r+4203*(t+1)
            self.assertEqual(geometry(t), (pin+1, pin, t+1+stop+1224))
