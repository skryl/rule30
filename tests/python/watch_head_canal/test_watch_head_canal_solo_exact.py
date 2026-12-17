from itertools import product
import unittest

from research.watch_head_canal.solo_exact import watch_head_canal_solo_exact as exact


class ExactTests(unittest.TestCase):
    def test_antiperiodic(self):
        for d in range(3):
            q = 1 << d
            for word, h in product(range(1 << (2*q)), range(d+1)):
                def read(i):
                    return (word >> (i % (2*q)) ^ (i // (2*q))) & 1
                t, p = exact.seek(read, d, h)
                self.assertLess(t, 5*q)
                self.assertEqual((read(t+2*q), read(t+2*q+1)), (0, p))
                for delay in (0, q, q >> h):
                    self.assertNotEqual((read(t+delay), read(t+delay+1)), (0, p))

    def test_source(self):
        path = list(exact.commands("00100", "00000", 300))
        self.assertEqual([k for k, r, c in path if c == "hit"], [170, 180, 190])
        self.assertEqual([k for k, r, c in path if c == "padding"], [194, 196, 198])
        self.assertEqual({c for _, _, c in exact.commands("00100", "00100", 300)}, {"miss"})

    def test_depth(self):
        for d, h in ((90, 12), (60, 12), (30, 24)):
            q = 1 << d
            count = 0

            # Keep the low part periodic over 2q.
            def wave(i):
                nonlocal count
                count += 1
                return (i // (2*q) ^ int((i % (2*q)) % 7 == 0)) & 1

            t, p = exact.seek(wave, d, h)
            self.assertLess(count, 8*(d+h+8))
            self.assertEqual((wave(t+2*q), wave(t+2*q+1)), (0, p))

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            exact.seek(lambda _: 1, 5, 2)
        with self.assertRaises(ValueError):
            exact.seek(lambda _: 0, 2, 3)

    @unittest.skipUnless(exact.EXE.is_file(), "make orbit_fast")
    def test_rejection(self):
        for kind, bits in zip(("zero", "quarter", "padding", "hit"), ("11", "01", "10", "00")):
            report = exact.fixture(kind)
            self.assertEqual(report[1:4], (54, "00", bits))
            self.assertEqual(report.alarm, 16537 if kind == "hit" else None)
            self.assertEqual(report[1:], exact.fixture(kind, backend="scalar")[1:])

    @unittest.skipUnless(exact.EXE.is_file(), "make orbit_fast")
    def test_other_socket(self):
        for kind in ("zero", "quarter", "padding", "hit"):
            r = exact.fixture(kind, 3, 1)
            self.assertEqual(r.expected, "01")
            self.assertEqual(r.alarm is not None, kind == "hit")


if __name__ == "__main__":
    unittest.main()
