import unittest

from research.general.grid_revisit import grid_revisit_majority_switch as switch


class SwitchTests(unittest.TestCase):
    def check(self, x):
        a, b = x.ordinary, x.suppressed
        self.assertEqual(a.keep+b.keep, 1)
        self.assertEqual(a.next_bit ^ a.old_flip ^ b.next_bit ^ b.old_flip, 1)
        self.assertEqual(a.selected ^ a.input_flip ^ b.selected ^ b.input_flip, 1)
        for u in (a, b):
            self.assertEqual(u.delay, 2-u.keep)
            self.assertEqual(u.keep, u.next_bit ^ u.old_flip)
            self.assertEqual(1-u.keep, u.selected ^ u.input_flip)

    def test_three_sites(self):
        for value in (1, 2, 3, 4):
            for at in (0, 1, 97):
                x = switch.trial((1, 2, 4), value, site=at, last=9)
                self.check(x)
                self.assertEqual(x.tick, x.trigger[0]-x.trigger[1]+at+1)
                self.assertEqual(x.operand[0]-x.operand[1], x.tick-at+2)
                self.assertGreater(x.operand[0], 0)

    def test_literal(self):
        for value, last in ((1, 2), (2, 4), (4, 5)):
            a = switch.trial((1, 2, 4), value, "1", last=last, literal=True)
            b = switch.trial((1, 2, 4), value, "0", last=last, literal=True)
            self.check(a)
            self.check(b)
            self.assertEqual((a.memory, b.memory), (1, 0))
            self.assertEqual(a.operand, (0, -a.tick-2))
            self.assertEqual(a.ordinary.input_flip, b.ordinary.selected)
            self.assertEqual(a.suppressed.input_flip, b.suppressed.selected)

    def test_errors(self):
        for args in (dict(last=2), dict(last=3, literal=True), dict(last=2, literal=True, bits=""),
                     dict(site=-1)):
            with self.assertRaises(ValueError):
                switch.trial((1,), 1, **args)
