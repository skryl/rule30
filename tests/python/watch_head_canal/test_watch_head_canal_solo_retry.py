import unittest
from itertools import product

from research.watch_head_canal.solo_retry import watch_head_canal_solo_retry as retry
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import C, D, F, hop


class RetryTests(unittest.TestCase):
    def test_exact_launch(self):
        for w in range(4096):
            self.assertEqual(hop(retry.B, w) in (C, D, F), (w & 7) == 4)

    def test_independent_bits(self):
        for idle, a, b, v in product(range(2), repeat=4):
            x = retry.program(idle, a, b, v)
            self.assertEqual([(x >> i) & 1 for i in (34, 44, 58)], [a, b, v])
            self.assertEqual(x & ((1 << 34)-1), retry.B)

    @unittest.skipUnless(retry.EXE.is_file(), "make orbit_fast")
    def test_accelerated_all_cases(self):
        for idle, a, b, v in product(range(2), repeat=4):
            for suffix in ("", "001011101"*17):
                first = 554 if a else 578 if b else 604 if v != idle else None
                control = retry.replay(idle, a, b, v, suffix=suffix, backend="scalar")
                fast = retry.replay(idle, a, b, v, suffix=suffix)
                self.assertEqual(control[1:], fast[1:])
                self.assertEqual(control[2], first)

    @unittest.skipUnless(retry.EXE.is_file(), "make orbit_fast")
    def test_flip(self):
        for j in range(137, 156):
            for v in (0, 1):
                start = retry.replay(1, 0, 0, v, j)
                changed = retry.replay(1, 0, 0, v, j, flip=True)
                self.assertEqual(start[2] is None, bool(v))
                self.assertEqual(changed[2] is None, not v)

    @unittest.skipUnless(retry.EXE.is_file(), "make orbit_fast")
    def test_mounted(self):
        for b, t, tick, v, observation in retry.fixture():
            self.assertEqual(tick, 17+8*(b+t))
            self.assertEqual(v, 1-b*t)
            self.assertEqual(observation[2], 7209 if b and t else None)


if __name__ == "__main__":
    unittest.main()
