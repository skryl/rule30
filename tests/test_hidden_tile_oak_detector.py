"""Exercise Oak's proof interface even with hostile, unspecified gap bits."""

from unittest import TestCase

from research.hidden_tile.oak_detector.hidden_tile_oak_detector import LENGTH, WORD, matches, wave


class TestOakDetector(TestCase):
    def test_unknown_gaps(self):
        positive = "".join(wave(True, i) for i in range(121715))
        negative = "".join(wave(False, i) for i in range(121715))
        self.assertEqual(WORD, positive[45:45+LENGTH])
        self.assertEqual(
            [i for i, (a, b) in enumerate(zip(negative, positive)) if a != b],
            [44, 46, 48])
        for gap in (WORD[:31289], WORD[1:31290], WORD[-31289:], "0"*31289, "1"*31289):
            stream = gap[:12967]+negative+gap+positive+gap+negative+gap+positive
            self.assertEqual(list(matches(stream)), [153004*k+13012 for k in (1, 3)])

    def test_almost(self):
        # The negative wave ends in 0. The next gap can thus forge
        # the first 31290 bits of the word, but the following wave stops it.
        prefix = wave(False, 121714)+WORD[1:-1]
        self.assertEqual(prefix, WORD[:-1])
        self.assertEqual(list(matches(prefix+wave(False, 0))), [])
        self.assertEqual(list(matches(prefix+WORD[-1])), [0])
        with self.assertRaises(ValueError):
            list(matches("1?0"))
