import unittest

from research.watch.fifteen.watch_fifteen import pack
from research.watch.relay.watch_relay import outward, pulses
from research.watch.relay_cycle.watch_relay_cycle import rail, replay
from research.watch.store.watch_store import _back


class Cyclic(unittest.TestCase):
    def test_equation(self):
        program = [(5, 1), (6, 1), (7, 0)]
        for stages in (program, program[:1]):
            size = 2500
            bits = rail(stages, size)
            check = bits
            for d, m in reversed(stages):
                head = outward(pack(d, 16*(1-m)), 15*d+5)
                check = (head+_back(check, pulses(d)))[:size]
            self.assertEqual(bits, check)

    def test_alternating(self):
        stages = [(5, 1)]
        for b in (0, 1):
            t = replay(stages, 20, value=b, extra=0x3458)
            self.assertEqual(t.site, -1598)
            self.assertEqual(t.last_tick, 4200)
            self.assertEqual(t.result, b)
            for j, v in enumerate(t.visits):
                self.assertEqual(v.site, 2-80*j)
                self.assertEqual(v.remaining == 0, v.old == 0)
                self.assertEqual(v.new, (1-b) ^ (j % 2))

    def test_diagnostic(self):
        stages = [(6, 1)]
        a = replay(stages, 21)
        b = replay(stages, 21, change=6)
        self.assertEqual(a.visits[:6], b.visits[:6])
        for x, y in zip(a.visits[6:], b.visits[6:]):
            self.assertEqual(x.new, 1-y.new)
            self.assertEqual(x.remaining >= 2, y.remaining == 0)

    def test_periodic_program(self):
        stages = [(5, 1), (8, 0), (6, 1)]
        v = replay(stages, 7)
        self.assertEqual(v.visits[:6], replay(stages, 2).visits)
        self.assertEqual(v.result, 0)
        self.assertEqual([u.command for u in v.visits], [1, 0, 1]*7)

    def test_limits(self):
        for stages in ([], [(4, 0)], [(5, 2)]):
            with self.assertRaises(ValueError):
                replay(stages, 2)
        with self.assertRaises(ValueError):
            replay([(5, 1)], 3, change=1)
