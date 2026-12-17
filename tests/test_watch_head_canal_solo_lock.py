import unittest
from itertools import product

from research.watch_head_canal.solo_lock import watch_head_canal_solo_lock as lock


class LockTests(unittest.TestCase):
    def test_phases(self):
        self.assertEqual([lock.phase(i) for i in range(5)], [126, 102, 76, 50, 26])
        self.assertEqual([lock.phase(i) for i in range(5, 16)],
                         [0, 111, 87, 61, 37, 11, 122, 101, 76, 50, 26])
        for t in range(5, 300):
            self.assertEqual(lock.location(t+11), lock.location(t)+1)
            self.assertEqual(lock.phase(t+11), lock.phase(t))
        with self.assertRaises(ValueError):
            lock.location(-1)

    def test_every_five_bit_suffix(self):
        for suffix in product("01", repeat=5):
            _, actual = lock.replay(49, "".join(suffix), "python")
            self.assertEqual(min(actual), -35)
            self.assertEqual(actual.index(-35), 11)

    @unittest.skipUnless(lock.EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for v in ("", "1"*100, "100110"*200):
            scalar = lock.replay(600, v, "scalar")[1]
            self.assertEqual(lock.replay(600, v)[1], scalar)
        _, changed = lock.replay(60, west_flip=(0, -37))
        self.assertEqual(changed[1], -36)


if __name__ == "__main__":
    unittest.main()
