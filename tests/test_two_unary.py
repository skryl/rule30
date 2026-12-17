from itertools import product
from unittest import TestCase

from research.two.unary.two_unary import State, TEST, decode, evolve, force, install, replay


class TwoUnaryTest(TestCase):
    def test_all_branches(self):
        for strict, x, y in product((False, True), range(6), range(6)):
            n = min(x, y)
            end = 64*n+59
            steps = replay(x, y, end+3*64, strict=strict, word=x*71+y)
            self.assertEqual(steps[2*n][:2], (64*n, State("x", x-n, y-n)))
            self.assertEqual(steps[2*n+2][0], end)
            if x <= y and (x < y) == strict:
                self.assertEqual(steps[-1][:2], (end, State("stop", 0, max(y-x-1, 0))))
            elif x <= y:
                self.assertEqual(steps[-1][:2], (end+192, State("growX", 3, max(y-x-1, 0))))
            else:
                self.assertEqual(steps[-1][:2], (end+192, State("growY", x-y-1, 3)))

    def test_isolated_controls(self):
        for x, y, r, s in product(range(2), repeat=4):
            row = install(x, y, word=0x39)
            self.assertEqual([row[TEST], row[TEST-1], row[TEST-2]], [1-x, 1-x, 1-y])
            self.assertEqual(force(row, r, s), [(59, bool(s))] if r else [])
            later = evolve(install(x+3, y+3, word=0x123), 192)
            self.assertEqual(force(later, r, s, "python"), [(59, bool(s))] if r else [])

    def test_payload(self):
        for strict in (False, True):
            for x, y in [(0, 0), (1, 2), (2, 1)]:
                early = replay(x, y, 220, strict=strict)
                other = replay(x, y, 220, strict=strict, word=(1 << 140)+55, backend="python")
                self.assertEqual(early, other)

    def test_snapshots(self):
        # No original register values or time go to the current-row decoder.
        for x, y, word in ((0, 0, 0), (0, 4, 3), (4, 0, 0), (2, 2, 0), (3, 5, 0x358)):
            row = install(x, y, word)
            for strict in (False, True):
                visits = replay(x, y, 500, word=word, strict=strict)
                by_time = {t: s for t, s, _ in visits}
                for t in sorted(set(by_time) | {1, 3, 59, 64, 123, 187, 320}):
                    now = evolve(row, t)
                    self.assertEqual(decode(now, strict=strict, width=word.bit_length()),
                                     by_time.get(t), (x, y, word, strict, t))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, 0, -1)
        with self.assertRaises(ValueError):
            decode(install(0, 0), width=1)
