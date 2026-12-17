from unittest import TestCase

from research.compass.tally.compass_tally import evolve
from research.copper.twice.copper_twice import PERIOD, age, prior, replay, short_stride, source


class TestCopperTwice(TestCase):
    def test_two_writes(self):
        for m in (0, 1, 5, 52, 53, 54, 80):
            block = "1" + "0"*(2*m+1)
            (x, u), (y, t) = source(m, 0), source(m, 1)
            self.assertEqual(x, "0"+block*2)
            self.assertEqual(y, block*2)
            self.assertGreater(u, t)
            scale = 1 << len(block)
            self.assertEqual(t, 11 + 16*scale*(1+scale))
            alt = "01" + "0"*(2*m) + block
            self.assertEqual(age(3, alt), age(0, "1010")+t)
            if m >= 53:
                self.assertEqual(t % PERIOD, 11)

    def test_short_clock(self):
        self.assertEqual(source(0, 1), ("1010", 331))
        self.assertEqual(source(0, 0), ("01010", 651))
        for k in (0, 1, 13, 100):
            p = short_stride(k)
            self.assertEqual((p % 2, p % 13), (1, 1))
            self.assertEqual(331*p, PERIOD*(163+331*13*k)+11)

    def test_only_one_pin(self):
        x, y = prior(0), prior(1)
        self.assertEqual([i-83 for i, (a, b) in enumerate(zip(x, y)) if a != b], [20])
        for k in (0xf0, 0xf1):
            self.assertEqual(evolve(k, 16), k ^ 1)

    def test_cone(self):
        for backend in ("python", "auto"):
            for lead, x, y in ((11, 0x780fe7fb2a, 0x788fe7fb2a),
                               (38, 0x422af87d2c, 0x42fca15c48)):
                self.assertEqual(replay(0, backend, lead=lead)[1:], (x, []))
                self.assertEqual(replay(1, backend, lead=lead)[1:], (y, [72]))
                self.assertEqual(replay(1, backend, lead=lead, veto=True)[1:], (y, []))

    def test_invalid(self):
        for m, b in ((-1, 0), (0, 2)):
            with self.assertRaises(ValueError):
                source(m, b)
        with self.assertRaises(ValueError):
            replay(0, veto=True)
        with self.assertRaises(ValueError):
            replay(1, lead=1)
