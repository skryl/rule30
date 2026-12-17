import unittest
from itertools import product

from research.watch_head_canal.tow import watch_head_canal_tow as tow


class TowTests(unittest.TestCase):
    def test_mount(self):
        with self.assertRaises(ValueError):
            tow.position(-1)
        for n in (0, 1, 9):
            j = tow.position(n)
            self.assertEqual((j-44)//19, 1849+137*n)
            for key in tow.KEYS:
                row = tow.install(key, n)
                self.assertEqual(row.data[j-768:], tow.bits(tow.suffix(key), 33))
                self.assertEqual(row.left, tow.WEST_TAIL)
                self.assertEqual(row.right, "0")

    @unittest.skipUnless(tow.EXE.is_file(), "make orbit_fast")
    def test_contacts(self):
        for key, v, w in product(tow.KEYS, (0, 1), (0, 1)):
            a, b, flag = tow.expected(key, v, w)
            for backend in ("scalar", "auto"):
                run = tow.replay(key, 0, v, w, backend, remote=backend == "auto")
                self.assertEqual(run[1], (a, b))
                self.assertEqual(run[2], 770 if b else 792 if a else 923)
                self.assertEqual(run[4], 121108 if backend == "auto" and flag else None)

    @unittest.skipUnless(tow.EXE.is_file(), "make orbit_fast")
    def test_distant(self):
        self.assertEqual(tow.replay("", 1)[4], 130013)
        self.assertIsNone(tow.replay("1", 1)[4])


if __name__ == "__main__":
    unittest.main()
