from unittest import TestCase

from research.double.live_mix import double_live_mix as mix
from research.general.orbits.orbits import sample


class MixedTest(TestCase):
    def test_growth_reversal_failure(self):
        visits = mix.replay(mix.STOP, 2, 2, word=0xDB)
        self.assertEqual([(e.tick, e.q, e.x, e.ok, e.scratch) for e in visits],
                         [(59, 0, 2, True, 1), (13115, 1, 3, True, 1),
                          (26171, 2, 2, False, 0), (39227, 3, 2, None, None)])
        self.assertEqual([e.branch_tick for e in visits], [6458, 19130, 31162, None])

    def test_repeated_unselected_halt(self):
        visits = mix.replay(mix.CYCLE, 2, 2)
        self.assertEqual([(e.q, e.x) for e in visits], [(0, 2), (1, 3)]*3)
        self.assertTrue(all(e.line is not None for e in visits))
        # The literal halt header also exists at the unused label.
        row = mix.install(mix.CYCLE, 1, 1)
        _, windows = sample(row, [(59, -64, len(mix.WORD)),
                                  (128*10+59, -64, len(mix.WORD))])
        self.assertNotEqual(windows[0], mix.WORD)
        self.assertEqual(windows[1], mix.WORD)
        observed = mix.observe(3, 1, 0, row, "python")
        self.assertEqual(observed, mix.replay(mix.CYCLE, 1, 1))
        self.assertEqual([e.q for e in observed], [0, 2])

    def test_unchanged_failure_after_payment(self):
        v = mix.replay(mix.CYCLE, 3, 3)
        self.assertEqual((v[0].ok, v[0].scratch, v[1].x), (False, 1, 3))
        self.assertIsNone(v[1].line)

    def test_zero_and_validation(self):
        visits = mix.replay(mix.CYCLE, 0, 0)
        self.assertEqual([(v.q, v.x, v.ok) for v in visits],
                         [(0, 0, True), (1, 0, True), (0, 0, True)])
        with self.assertRaises(ValueError):
            mix.operand(1, 0, 1)
        with self.assertRaises(ValueError):
            mix.ruler((mix.Order(2, 2, 0),), 2)
        with self.assertRaises(ValueError):
            mix.ruler((mix.Order(4, 0, 0),), 2)
