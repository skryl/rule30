import unittest

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import ARMED, LATE, install, verify
from research.quick_stop.free_wave.quick_stop_free_wave import HOT, MISS, Wave, replay, validate


class WaveTests(unittest.TestCase):
    def test_tables(self):
        self.assertEqual(validate(), (5631, 874, 155, 449, 11, 17))

    def test_pair(self):
        a, b = 0x37FA5A8E, 0x3FFA5A8E
        self.assertEqual(a ^ b, 1 << 27)
        self.assertEqual(replay(a, 16, "python"), Wave(4, 39, 49, 0, 76, 120))
        self.assertEqual(replay(b, 16, "python"), Wave(4, 125, 49, 1, 76, 98))

    def test_six(self):
        seeds = (265, 289, 480, 1100, 20144, 28848)
        runs = [replay(ARMED | j << 20, 14, "python") for j in seeds]
        self.assertEqual({r.launch for r in runs}, {2})
        self.assertEqual({r.operand for r in runs}, {7, 29, 39, 45, 93, 125})

    def test_coverage(self):
        operands = set()
        seeds = (33, 150, 4, 38, 306, 2084, 57, 112, 2270, 534, 15, 0, 58,
                 4528, 36, 143, 17, 7552, 142, 1833, 34)
        for j in seeds:
            x = install(ARMED | j << 20)
            engine, rows = sample(x, [(t, 0, 28) for t in range(44)], "python")
            r = verify(engine, rows)
            self.assertIn(r.launch, (3, None))
            value = int(rows[33][21:28][::-1], 2)
            self.assertEqual(value in HOT, r.launch == 3)
            operands.add(value)
        self.assertEqual(operands, set(HOT+MISS))

    def test_long(self):
        self.assertEqual(replay(LATE), Wave(123, 125, 1358, 1, 1385, 1407))
        self.assertIsNone(replay(SEED).launch)

    def test_invalid(self):
        for z, n in ((SEED, 3), (ARMED | 3 << 20, 6), (ARMED | 9 << 20, 6)):
            with self.assertRaises(ValueError):
                replay(z, n)
