import unittest

from research.compass_growth.counter_digits.compass_growth_counter_digits import geometry, pack, replay, taps
from research.general.orbits.orbits import EXE, sample


class TestDigits(unittest.TestCase):
    def test_all_phases(self):
        w = pack(0, 0, 1)
        trials = [replay(w, gap=d, backend="python") for d in range(13, 24)]
        self.assertEqual({t.stage for t in trials}, set(range(7)))
        for t in trials:
            self.assertEqual(t.tick-15, t.site-t.ray)
            self.assertEqual((t.tick-5) % 11, t.stage+1)
            self.assertIn(t.site, range(528-13, 528-8))
            self.assertEqual(t.first-t.tick+t.stage, 1032)

    def test_late_wave(self):
        r = replay(pack(0, 0, 1), gap=2222, backend="python")
        self.assertEqual((r.ray, r.tick, r.site, r.first), (-1694, 2228, 519, 3260))
        r = replay(pack(2, 1, 1), gap=20, backend="python")
        self.assertEqual((r.stage, r.tick, r.first), (6, 53, 7319))

    def test_checked_digit(self):
        w = pack(0, 0, 1)
        r = replay(w, 17, "python")
        self.assertEqual((r.ray, r.gap, r.tick, r.site, r.first), (515, 13, 17, 517, 1049))
        rays = taps(w, 20)
        self.assertEqual(rays[17], r.ray)
        self.assertTrue(all(j > k for j, k in zip(rays, rays[1:])))

    def test_same_digits_every_tick_and_at_stride_143(self):
        for w in (pack(0, 0, 1), pack(1, 0, 0), pack(0, 1, 0)):
            rays = taps(w, 9)
            self.assertEqual(rays, taps(w, len(rays), 143))
            seed, start, _, _ = geometry(w)
            for i, k, stride in ((0, 7, 1), (2, 5, 1), (0, 5, 143)):
                times = [3+stride*(m << i) for m in range(1 << k)]
                windows = [(start+t, j+t, 1) for t in times for j in rays[i:i+k]]
                raw = sample(seed, windows, "python")[1]
                values = {"".join(raw[p:p+k]) for p in range(0, len(raw), k)}
                self.assertEqual(len(values), 1 << k)

    def test_preconditions(self):
        w = pack(0, 0, 1)
        for args in (dict(k=16), dict(gap=12), dict(k=-1), {}, dict(gap=13, k=17)):
            with self.assertRaises(ValueError):
                replay(w, **args)
        with self.assertRaises(ValueError):
            replay(pack(0, 0, 0), gap=13)
        with self.assertRaises(ValueError):
            taps(w, 3, 2)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        w = pack(0, 0, 1)
        a = replay(w, 17, "scalar")
        b = replay(w, 17, "python")
        self.assertEqual(a, type(b)("scalar", b.ray, b.gap, b.tick, b.site, b.stage, b.first))
