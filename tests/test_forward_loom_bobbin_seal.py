from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.clone.forward_loom_bobbin_clone import inspect
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import clock, drive
from research.forward_loom_bobbin.seal.forward_loom_bobbin_seal import resolve, retreat, survey


class TestSeal(TestCase):
    def test_graph(self):
        self.assertEqual([survey(k) for k in range(1, 5)], [
            (5, 0, 0, 5, 0, 0, 0),
            (25, 4, 2, 17, 2, 2, 0),
            (125, 6, 0, 119, 6, 27, 2),
            (625, 24, 2, 589, 22, 108, 53),
        ])
        with self.assertRaisesRegex(ValueError, "phases"):
            survey(5)

    def test_inverse(self):
        for s in product(range(5), repeat=4):
            for w in ((), (3,), (0, 4, 3, 3, 4, 2), (3,)*13+(1, 4)):
                q, y = drive(s, w)
                self.assertEqual(retreat(q, w), (s, y))

    def test_rejected_debts(self):
        self.assertEqual(resolve((2, 4), (1, 2)).reason, "cycle")
        self.assertEqual(resolve((4, 3), (0,)).reason, "closed")
        self.assertEqual(resolve((3, 4), ()).reason, "balanced")

    def test_closure_distinction(self):
        # A Gear page really closes. Its next four-sweep word is identical.
        s = PHASES
        w = clock("0110")
        self.assertEqual(inspect(s, w).phases, s[1:]+s[:1])
        self.assertEqual(drive(s, w), (s[1:]+s[:1], w))
        # With external phases 43 a prefix can replicate forever by substitution.
        growing = inspect((4, 3), (0,))
        self.assertTrue(growing.word)
        self.assertFalse(growing.closes)
