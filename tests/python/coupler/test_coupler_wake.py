from pathlib import Path
import unittest

from research.coupler.overview.coupler import install
from research.coupler.wake.coupler_wake import low, masks, replay, seed, SEEDS


class TestWake(unittest.TestCase):
    def test_masks(self):
        source = Path(__file__).resolve().parents[3] / "Rule30" / "CouplerWakeTable.lean"
        text = source.read_text(encoding="utf-8")
        values = masks()
        self.assertEqual(sum(x.bit_count() for x in values), 1474)
        for p, mask in enumerate(values):
            self.assertIn(f"  | {p} => {low(p)}\n", text)
            self.assertIn(f"  | {p} => 0x{mask:x}\n", text)

    def test_both_slots(self):
        for backend in ("auto", "python"):
            for word, t in zip(SEEDS, (30, 36)):
                self.assertEqual(replay(seed(word), 130, backend=backend)[1:], (t, 39, 40))
                self.assertEqual(replay(seed(word-256), 130, backend=backend)[1:],
                                 (None, None, None))

    def test_diagnostic(self):
        # Tick 30 is sampled before applying the flip.
        for backend in ("auto", "python"):
            self.assertEqual(replay(seed(SEEDS[0]), 130, flip=(30, 4), backend=backend)[1:],
                             (30, None, None))

    def test_longer_lines(self):
        for m in (0, 1):
            links, at = 7+13*m, 975+1677*m
            mode, contact, hit, failure = replay(install(links, 0), at+13)
            self.assertIn(contact, (at-9, at-3))
            self.assertEqual((hit, failure), (at, at+1))
            self.assertEqual(replay(install(links, 1), at+13)[1:], (None, None, None))
