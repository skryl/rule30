import unittest
from itertools import product

from research.flare.forest.flare_forest import allot, source
from research.flare.partial.flare_partial import certified, enabled, patch, proxy, replay, robust
from research.general.rule30.rule30 import words


def clean_stop(rules, tape, steps):
    for j in range(steps):
        if not tape:
            return True
        b, tape = tape[0], tape[1:]
        if b == "1":
            addition = rules[j % len(rules)]
            if len(addition) % len(rules):
                return False
            tape += addition
    return not tape


class Partial(unittest.TestCase):
    def test_independent(self):
        for p in product(words(2), repeat=2):
            for w in words(4):
                bound = allot(proxy(p), len(w))
                report = enabled(p, w)
                self.assertEqual(report, clean_stop(p, w, bound), (p, w))
                if certified(p):
                    self.assertEqual(report, source(p, w, bound)[0] is not None, (p, w))

    def test_generated(self):
        p = ("1111", "100", "")
        self.assertEqual(robust(p), {0})
        self.assertTrue(certified(p))
        self.assertEqual(source(p, "01", 5), (5, ""))
        self.assertEqual(source(p, "010", 4), (None, "001111"))
        self.assertTrue(enabled(p, "01"))
        self.assertFalse(enabled(p, "010"))

    def test_false_negatives(self):
        p = ("0", "")
        self.assertFalse(certified(p))
        for i in range(100):
            w = "00"*i+"1"
            self.assertEqual(source(p, w, 2*i+2), (2*i+2, ""))
            self.assertFalse(enabled(p, w))
        visits, signals = replay(p, "1")
        self.assertEqual([(v.tick, v.tape) for v in visits], [(0, "1"), (20, "0"), (44, "")])
        self.assertEqual(signals, (None, None))
        self.assertEqual(replay(p, "0")[1], (44083, 44084))

    def test_unchanged_program(self):
        p = ("0", "")
        self.assertEqual(proxy(p), ("11", ""))
        self.assertTrue(patch(p, "1").data.endswith("10"))
        for bad in [(), ("x",), ("0", "2")]:
            with self.assertRaises(ValueError):
                proxy(bad)
