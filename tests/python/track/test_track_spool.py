"""Growing observations, independent transitions and period cancellation."""
import unittest

from research.general.ring_scan.ring_scan import bits, direct, pack, passes, push, scan
from research.track.spool.track_spool import X, branch, cut_x, cut_y, ordered, replay, sample


class Spool(unittest.TestCase):
    def test_source(self):
        rows = list(replay(8))
        self.assertEqual(len(rows), 16)
        for k, y, phase, word in rows:
            self.assertEqual(phase, 4)
            self.assertEqual(len(word), (48 if y else 16) << k)

    def test_unique_sites(self):
        for k in range(8):
            for y in (False, True):
                for layout in (branch, ordered):
                    rays = layout(k, y)
                    self.assertEqual(len(set(rays)), len(rays))
                    self.assertGreater(min(rays), 0)
                    self.assertLess(max(rays), 216 << k)
                    if layout == ordered:
                        self.assertEqual(rays, sorted(rays))

    def test_branch(self):
        for k in range(5):
            old = branch(k, False)
            active = branch(k, True)
            new = branch(k + 1, False)
            for i in range(1 << k):
                first = old[16 * i + 9]
                y = [active[48 * i + r] for r in (14, 23, 30, 39)]
                x = [new[32 * i + r] for r in (0, 9, 16, 25)]
                self.assertEqual(y, x)
                self.assertEqual(first, y[1])
                self.assertEqual(cut_x(k, i), (first, "0000", "1011"))

    def test_ordered_effect_and_cancellation(self):
        for k in range(3):
            x = list(sample(k, False))
            y = sample(k, True)
            for ray in ordered(k, False):
                if not x[ray]:
                    continue
                x[ray] = 0
                edited = scan(x)[0]
                self.assertTrue(all(not edited[i] for i in ordered(k, True) if y[i]))
                self.assertEqual(bits(push(pack(edited)), len(x)), tuple(x))
                x[ray] = 1

    def test_independent_y(self):
        for m in range(256):
            mask = f"{m:08b}"
            expect = "".join(X[i % 2] if b == "1" else "0" * 8 for i, b in enumerate(mask))
            self.assertEqual(cut_y(1, mask), expect)

    def test_shortened_literal_prefix(self):
        for w in (8, 12, 16):
            for r in (7, 8):
                self.assertEqual(bits(direct(1, w, (1 << w) - r), w),
                                 passes((1,) + (0,) * (w - 1), r))
        x = direct(1, 12, (1 << 12) - 7)
        for i in range(12):
            hit = x ^ (1 << i)
            y = direct(hit, 12, (1 << 13) - (1 << 12) - 1)
            self.assertEqual(bits(y, 12), scan(bits(hit, 12))[0])
            self.assertEqual(direct(y, 12, 1), hit)


if __name__ == "__main__":
    unittest.main()
