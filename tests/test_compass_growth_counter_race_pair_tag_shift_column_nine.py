import unittest

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import PROGRAM, block, tape
from research.compass_growth.counter_race_pair_tag_shift_column.compass_growth_counter_race_pair_tag_shift_column import (
    EMPTY, IDLE, Token, install as next_board,
)
from research.compass_growth.counter_race_pair_tag_shift_column_nine.compass_growth_counter_race_pair_tag_shift_column_nine import direct, install, replay
from research.general.orbits.orbits import first, sample


class TestNineColumn(unittest.TestCase):
    def test_first_row(self):
        for k in (None, 0, 1):
            w = tape(1, k)
            column = next_board(w)
            _, (following,) = sample(install(w), [(1, column.start, len(column.data))])
            self.assertEqual(following, column.data)
            self.assertEqual(column.left, install(w).left)

    def test_reports(self):
        for n in range(4):
            w = tape(n)
            stop = 44*block(n)
            run = replay(n)
            self.assertEqual(run.first, (stop+8, stop+11))
            self.assertEqual(run.compact, (IDLE,)*3+run.fast)
            self.assertEqual(run.fast[:8], (IDLE,)*8)
            for i, (_, state) in enumerate(PROGRAM.states(w, 8*block(n))):
                t = 8+11*(i//2)+i % 2
                self.assertEqual(run.fast[t], Token(i % 2+1, state[0]) if state else EMPTY)
            for word, t in zip(("10100101", "1111"), run.first):
                self.assertEqual(first(install(w), word, t+80, site=8, vertical=True)[1], t)

    def test_earliest(self):
        for n in range(3):
            a = replay(n)
            b = replay(n+1)
            t = a.first[0]
            self.assertEqual(a.stream[:t], b.stream[:t])
            self.assertNotEqual(a.stream[t], b.stream[t])

    def test_no_gain(self):
        for n, k in ((0, 0), (2, 0), (2, 2)):
            a = replay(n)
            b = replay(n, k)
            slow = a.first[1]
            self.assertTrue(all(a.stream[t-6:t+1] in b.stream for t in range(6, slow)))
            self.assertNotIn("1111", b.stream)
            self.assertNotIn("10100101", b.stream)
            self.assertEqual(b.first, (None, None))

    def test_eight_bit_collisions(self):
        v = replay(0)
        self.assertEqual(v.stream[2:10], v.stream[5:13])
        self.assertEqual(v.stream[5:13], v.stream[13:21])
        self.assertEqual(v.fast[9], Token(2, "0"))
        self.assertEqual(v.fast[12], IDLE)
        self.assertEqual(v.compact[12], Token(2, "0"))
        self.assertEqual(v.compact[20], IDLE)

    def test_column_independence(self):
        for n in range(2):
            a = replay(n, n, laps=180)
            b = replay(n+2, n, laps=180)
            self.assertEqual(a.stream, b.stream[:len(a.stream)])
            self.assertNotEqual(len(tape(n, n)), len(tape(n+2, n)))
            t = 22*block(n)+7
            self.assertEqual(a.stream[t+11:t+11+88], "11000000010"*8)

    def test_edits(self):
        cases = ({"marker": 0, "remove": True}, {"insert": 0}, {"insert": 21},
                 {"admit": 0}, {"admit": 1}, {"admit": 43})
        for opts in cases:
            run = replay(0, **opts)
            self.assertEqual(run.compact, ((IDLE,)*3+run.fast)[:len(run.compact)])
            self.assertEqual(run.first, (492, 495) if opts.get("remove") else (None, None))
            self.assertEqual(run, replay(0, backend="python", **opts))

    def test_register(self):
        self.assertEqual(direct("10100101"), EMPTY)
        self.assertEqual(direct("1111", True), EMPTY)
        self.assertEqual(direct("1111"), IDLE)
        for bits in ("a", "1"*10):
            with self.assertRaises(ValueError):
                direct(bits)


if __name__ == "__main__":
    unittest.main()
