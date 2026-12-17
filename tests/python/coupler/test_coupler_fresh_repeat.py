import unittest

from research.coupler.fresh_repeat.coupler_fresh_repeat import Op, compile_stream, replay
from research.general.orbits.orbits import EXE


class FreshRepeatTests(unittest.TestCase):
    data = (0, 1, 0)

    def test_prefix(self):
        ops = [Op(50, 1, 1, 1, 0, int(v)) for v in "1011"]
        row, steps = compile_stream(self.data, ops)
        self.assertEqual(replay(row, steps, self.data)[1:], (3154, 817, (0, 1, 1)))
        self.assertEqual([s.common for s in steps], [100, 90, 78, 90])
        self.assertEqual([s.delay for s in steps], [657, 279, 332, 584])
        self.assertEqual((row.start, row.left, row.right), (-3971, "0", "0"))
        for n in (0, 2):
            r, s = compile_stream(self.data, ops[:n])
            self.assertTrue(row.data.endswith(r.data))
            self.assertEqual(steps[:n], s)
            self.assertEqual(replay(row, s, self.data)[1:], replay(r, s, self.data, "python")[1:])

    def test_sample_selects_age(self):
        low, a = compile_stream(self.data, [Op(0, 0, 1, 0, 1, 0)])
        high, b = compile_stream(self.data, [Op(0, 0, 1, 0, 1, 1)])
        self.assertEqual((a[0].age, b[0].age), (0, 1))
        self.assertEqual(a[0].other, b[0].age)
        self.assertEqual(a[0].delay, b[0].delay)
        self.assertEqual(low.data[-245:], high.data[-245:])
        self.assertEqual(replay(low, a, self.data)[-1], (1, 0, 1))
        self.assertEqual(replay(high, b, self.data)[-1], (1, 0, 0))

    @unittest.skipUnless(EXE.is_file(), "native cones")
    def test_increasing_depths(self):
        ops = [Op(50+25*i, 0, i%2, i//2%2, i//4, int(v)) for i, v in enumerate("10010101")]
        row, steps = compile_stream(self.data, ops)
        self.assertEqual([s.common for s in steps], [80, 78, 100, 126, 164, 190, 200, 238])
        self.assertEqual(replay(row, steps, self.data)[1:], (9826, 2713, (1, 1, 1)))
        self.assertEqual(row.start, -12539)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            compile_stream((0, 1), [])
        with self.assertRaises(ValueError):
            compile_stream(self.data, [Op(-1, 0, 0, 0, 0, 0)])
