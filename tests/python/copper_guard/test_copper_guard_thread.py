from unittest import TestCase

from research.copper_guard.thread.copper_guard_thread import HEADER, check, tune, word


class TestGuardThread(TestCase):
    def test_common_writes(self):
        self.assertEqual(len(HEADER), 68)
        for s in range(7):
            pairs = check(s)
            self.assertEqual(len(pairs), s+1)
            self.assertEqual(len({p.launch+p.lag for p in pairs}), 1)
            for p in pairs:
                self.assertEqual(p.choice, 4*p.j+2)
                self.assertEqual(p.mark, 8*s+12)
                self.assertLess(p.quiet, p.launch)

    def test_layout(self):
        for s in range(8):
            k = 4*(12*s+17)
            for r in (0, 1, 23, 1463):
                p = tune(s, lambda t: ((t >> (k+1)) ^ ((r*t) >> (k-3))) & 1)
                self.assertEqual(p % 4, 1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            check(-2)
        with self.assertRaises(ValueError):
            word(3, 4, 0)
