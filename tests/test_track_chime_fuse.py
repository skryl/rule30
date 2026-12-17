import unittest
from itertools import product

from research.track_chime.fuse.track_chime_fuse import CHANGED, OFF, ON, PAYLOAD, core, digits, install, replay, scale, terminal


class FuseTests(unittest.TestCase):
    def test_local_code(self):
        self.assertEqual(CHANGED, (14, 18, 22, 26, 30, 34, 62, 74,
                                   82, 90, 102, 106, 110, 118, 122, 138))
        self.assertEqual(len(PAYLOAD), 33)
        for tile, size in ((OFF, 2480), (ON, 1952)):
            data = tile[2::4].replace("1", PAYLOAD+"0")
            self.assertEqual(len(data), size)
            self.assertNotIn("1", data[15::16])

    def test_same_sites(self):
        base = install("0000")
        for i in range(4):
            row = install("0"*i+"1"+"0"*(3-i))
            self.assertEqual((base.left, base.right, base.start, len(base.data)),
                             (row.left, row.right, 73, len(row.data)))
            diff = [j+73 for j, (x, y) in enumerate(zip(base.data, row.data)) if x != y]
            self.assertEqual(diff, [77+548*i+q for q in CHANGED])

    def test_scale(self):
        for n in range(50):
            self.assertGreater(scale(n), 33*n)
            self.assertLessEqual(scale(n), 66*n+2)
        self.assertEqual(len(digits("0000")), 698469)
        self.assertEqual(core(""), "0"*42+"100")
        self.assertFalse(terminal(""))

    def test_all_subsets(self):
        first = [304, 2190, 4073, 5944]
        for vector in product("01", repeat=4):
            word = "".join(vector)
            hit = word.find("1")
            self.assertEqual(terminal(word), hit >= 0)
            self.assertEqual(replay(word)[1], first[hit] if hit >= 0 else None)

    def test_delay(self):
        self.assertEqual(replay("00000001")[1], 13435)
        self.assertIsNone(replay("")[1])


if __name__ == "__main__":
    unittest.main()
