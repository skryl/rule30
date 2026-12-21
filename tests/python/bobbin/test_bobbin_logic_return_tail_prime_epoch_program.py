import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_program as prog


class ProgramTest(unittest.TestCase):
    def test_certificate(self):
        prog.verify()

    def test_every_word(self):
        for k, n in prog.SIZES.items():
            for p in range(n):
                _, beats = prog.replay(k, p, p % 8, 32, k)
                self.assertEqual(beats[-1].program, p)
                if k == 2:
                    expected = (p % 8, p // 8)
                else:
                    pair = (3, 6) if k == 4 else (5, 6)
                    expected = tuple(pair[(p >> j) & 1] for j in range(k))
                self.assertEqual(tuple(z.instruction for z in beats[:-1]), expected)

    def test_noncommuting(self):
        for a, b in ((3, 6), (5, 6)):
            for z in range(4):
                self.assertEqual(prog.apply(a, prog.apply(b, z)) ^
                                 prog.apply(b, prog.apply(a, z)), 2)

    def test_common_layout(self):
        rows = [prog.board(k, 5, 47, 64) for k in prog.SIZES]
        for row in rows:
            self.assertEqual((row.start, row.left, row.right), (-231, "0", prog.WIND))
            self.assertEqual(int(row.data[:64], 2), 47)

    def test_suffix(self):
        for k in prog.SIZES:
            a, b = (prog.replay(k, 13, x, 80, 25)[1] for x in (3, 3 | (1 << 77)))
            for x, y in zip(a, b):
                self.assertEqual((x.register ^ y.register) & ((1 << 78)-1), 1 << 77)

    def test_python(self):
        args = (8, 185, 11, 33, 8)
        self.assertEqual(prog.replay(*args)[1], prog.replay(*args, backend="python")[1])

    def test_bounds(self):
        for length, value in ((1, 0), (2, 64), (4, 16), (8, -1)):
            with self.assertRaises(ValueError):
                prog.compile_word(length, value)
