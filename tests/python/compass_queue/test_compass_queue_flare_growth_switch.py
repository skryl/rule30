"""One-command-per-bit detector for arbitrary tapes of the growing program."""
from unittest import TestCase

from research.compass_queue.flare_growth.compass_queue_flare_growth import PROGRAM
from research.compass_queue.flare_growth_switch.compass_queue_flare_growth_switch import check, commands, detected, operations
from research.forward_loom.switch.forward_loom_switch import evaluate
from research.general.rule30.rule30 import words


class TestGrowthSwitch(TestCase):
    def test_language(self):
        for w in words(10):
            hit = any(p == 3 and t.startswith("1") for p, t in PROGRAM.states(w, 160))
            self.assertEqual(detected(w), hit, w)
            self.assertEqual(len(commands(w)), len(w))
            self.assertEqual(len(operations(w)), 4*len(w))
            self.assertEqual(evaluate(operations(w), 2) == 0, hit, w)

    def test_independence(self):
        for n in range(1, 17):
            for j in range(n):
                w = "0"*j+"1"+"0"*(n-j-1)
                changes = [k for k, pair in enumerate(zip(commands("0"*n), commands(w)))
                           if pair[0] != pair[1]]
                self.assertLessEqual(len(changes), 1)
                if changes:
                    pos = sum(len(w[m::4]) for m in range(j % 4))+j//4
                    self.assertEqual(changes, [pos])

    def test_physical(self):
        for word, alarm in (("", None), ("1", 21752), ("10", None), ("1100", 86960)):
            self.assertEqual(check(word)[2], alarm)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            commands("01102")
