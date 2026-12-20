import random
import unittest
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twenty_three_fence as f
from research.bobbin.relay import bobbin_relay_rail_twenty_three_meter as m
from research.general.orbits.orbits import EXE


class Fence(unittest.TestCase):
    def test_grid(self):
        for t in range(540):
            z = f.line(t)
            self.assertLessEqual(27*z+13*t, -638)
            self.assertGreater(27*(z+1)+13*t, -638)
            self.assertEqual(27*z+13*t == -638, t % 27 == 7)
        self.assertEqual(f.line(547), -287)

    def test_scalar(self):
        row = m.install("1", "0", "-")
        self.assertEqual(f.listen(row, 547, backend="python")[1], f.Report(520, 547))
        for t in (0, 11, 12, 519, 520, 546):
            self.assertEqual(f.listen(row, t)[1], f.Report(None if t < 520 else 520, None))
        with self.assertRaises(ValueError):
            f.listen(row, -1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for generated operand streams")
    def test_programs(self):
        def check(a, b, ops, carry):
            row = m.install(a, b, ops, carry)
            count = 0
            expected = f.Report(None, None)
            for j, (x, y, op) in enumerate(zip(a, b, ops, strict=True)):
                total = int(x)+int(y)+carry
                carry, bit = divmod(total, 2)
                count += bit*{".": 0, "+": 1, "-": -1}[op]
                if count < 0:
                    expected = f.Report(j*540+(547 if total == 3 else 520), j*540+547)
                    break
            _, actual = f.listen(row, 540*len(ops)+7)
            self.assertEqual(actual, expected, (a, b, ops, carry))

        for a, b, op, c in product("01", "01", ".+-", (0, 1)):
            check(a, b, op, c)
        rng = random.Random(260)
        for _ in range(32):
            p, q, ops = ("".join(rng.choices(s, k=8)) for s in ("01", "01", ".+-"))
            check(p, q, ops, rng.randrange(2))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the late alarm")
    def test_switch(self):
        for n in (0, 1, 7):
            t = 540*(4*n+3)
            for bit in (0, 1):
                _, report = f.listen(m.switch(n, bit), t+1080)
                self.assertEqual(report, f.Report(None, None) if bit else f.Report(t+520, t+547))
