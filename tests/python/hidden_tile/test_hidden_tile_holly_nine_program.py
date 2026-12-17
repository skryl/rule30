import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine_program.hidden_tile_holly_nine_program import TICKS, action, compile_table, keys
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import replay
from research.general.orbits.orbits import EXE


class NineProgramTests(unittest.TestCase):
    def test_table_domain(self):
        for m in ((), range(8), range(10), (9,)*9, (-1,)*9):
            with self.assertRaises(ValueError):
                compile_table(m)

    def test_every_key(self):
        self.assertEqual(len(keys()), 162)
        for q, word in enumerate(keys()):
            merge, r = divmod(q, 81)
            a, b = divmod(r, 9)
            self.assertEqual(len(word), 11)
            self.assertFalse(set(word) - {0, 1, 2, 3, 4, 6, 8})
            for i in range(9):
                expected = b if i == a else a if i == b and not merge else i
                self.assertEqual(action(word, i), expected)

    def test_tables(self):
        self.assertEqual(TICKS, 1228700)
        for table in (range(9), range(8, -1, -1), (4,)*9, (5, 7, 0, 2, 1, 0, 4, 5, 8)):
            program = compile_table(table)
            self.assertEqual((program[0], len(program)), (5, 100))
            self.assertEqual(tuple(action(program, i) for i in range(9)), tuple(table))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_merge_cone(self):
        # Execute one of the destructive words on each side of its collision.
        for i in (2, 6):
            _, path = replay(keys()[81+2*9+6], i, right="101")
            self.assertEqual(path[-1], 6)


if __name__ == "__main__":
    unittest.main()
