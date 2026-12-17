import random
import unittest

from research.compass_bell.seven_shoal import compass_bell_aperture_seven_shoal as shoal


class ShoalTest(unittest.TestCase):
    def check_passes(self, f):
        self.assertEqual(shoal.decode(shoal.positions(f)), (f.t, f.d, f.m, f.bits))
        self.assertEqual(shoal.direct(f), shoal.advance(f, timed=True))

    def test_binary(self):
        for commands in ((), (1,), (0, 0), (3,)):
            for x in (0, 1, 2, 3, 164):
                with self.subTest(commands=commands, x=x):
                    self.check_passes(shoal.prepare(commands, x))

    def test_timestamps(self):
        for t in (1, 28, 154, 155, 308, 309):
            f = shoal.prepare((), 164)
            self.check_passes(f._replace(t=t, bits=(f.bits & ~1) | shoal.west(t, 0)))

    def test_bounds(self):
        for commands, x, k in (((0,), 0, 4), ((), 0, 2), ((), -1, 5)):
            with self.assertRaises(ValueError):
                shoal.prepare(commands, x, k)

    def test_stock_free(self):
        gen = random.Random(30)
        for x in [0, 164, 2110]+[gen.getrandbits(88) for _ in range(80)]:
            first = next(t for t, p in enumerate(shoal.replay((), x, 27)) if p)
            self.assertLess(first, 27)
            if x == 2110:
                self.assertEqual(first, 26)
        s = list(shoal.replay((), 164, 640))
        self.assertFalse(any(p and p.phase for p in s))
        self.assertTrue(all(any(s[i:i+27]) for i in range(0, 610, 30)))

    def test_quarter(self):
        for args, hit in (
            ((4, 4), None),
            ((4, 3), 210),
            ((3, 4), 211),
            ((4, 4, 6, 1, 1), 305),
            ((4, 4, 6, 0, 0, "1?"), 405),
        ):
            with self.subTest(args=args):
                events = list(shoal.replay(*shoal.counter(*args), 480))
                self.assertEqual(next((t for t, p in enumerate(events) if p and p.phase), None), hit)
                for j in range(min(args[:2])+4):
                    self.assertEqual(events[30*j].phase, 0)

    def test_sentry(self):
        for top, hit in ((0x4602F3, 25310), (0x460278, None)):
            x = 0xABF1DE4 + (0x7E4A << 28) + (top << 43)
            events = list(shoal.replay((), x, 25311))
            self.assertEqual(next((t for t, p in enumerate(events) if p and p.phase), None), hit)
            for j in range(843):
                self.assertTrue(any(events[30*j:30*j+27]))


if __name__ == "__main__":
    unittest.main()
