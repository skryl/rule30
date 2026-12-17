import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.tag.tag_relay_apex_tag import (
    PERIOD, WORDS, board, controls, issue, observed, replay, step, supply, tape,
)


class ApexTag(unittest.TestCase):
    def test_dictionary_and_cycle(self):
        self.assertEqual(len(set(WORDS)), 16)
        self.assertEqual(WORDS[5], "")
        self.assertEqual(max(map(len, WORDS)), 7)
        current = list(WORDS)
        accepted = set()
        for k in range(9):
            if k % 3 == 2:
                accepted.update(len(w) - 1 for w in current if w.startswith("1"))
            current = [step(w, k) for w in current]
            self.assertTrue(set(current) <= set(WORDS))
            if k == 5:
                first = current
        self.assertEqual(accepted, {0, 1, 3, 4})
        self.assertEqual(current, first)
        self.assertEqual([i for i, w in enumerate(current) if not w], [1, 5, 8, 9, 13, 14, 15])
        for i in (3, 6, 4, 10):
            self.assertEqual(current[i], WORDS[i])

    def test_commands(self):
        self.assertEqual(PERIOD, 17380)
        self.assertNotEqual(controls(False), controls(True))
        for k in range(3):
            face, trace = controls(k == 2)
            self.assertEqual((len(face), len(trace)), (369, 260))
            self.assertEqual(supply(k, "0101", "python"), supply(k+3, "0101", "python"))
        self.assertEqual(supply(0), supply(1))

    def test_empty_execution_and_validation(self):
        for i, w in enumerate(WORDS):
            self.assertEqual(board(i, 0).data, word(PHASES[i], WIDTHS[i]))
            self.assertEqual(replay(i, 0, backend="python")[2], (w,))
        with self.assertRaises(ValueError):
            board(16, 0)
        with self.assertRaises(ValueError):
            tape(-1)
        with self.assertRaises(AssertionError):
            observed("10100000010000")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_raw_all_initial_words(self):
        suffix = "1110110110"
        prefix = tape(3, suffix)
        self.assertEqual(len(prefix), 3*PERIOD + len(suffix))
        self.assertTrue(prefix.endswith(issue(0)))
        self.assertEqual(issue(0), issue(1))
        self.assertNotEqual(issue(0), issue(2))
        for i, w in enumerate(WORDS):
            row = board(i, 3, suffix)
            self.assertEqual(row.data[:-WIDTHS[i]], prefix)
            _, ticks, path = replay(i, 3, suffix, left="10010", right="01101")
            self.assertEqual(ticks, 3*PERIOD)
            self.assertEqual(path[0], w)
            self.assertEqual(path[3], step(w[2:], 2))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_two_laps_and_delayed_empty(self):
        for i in (3, 6, 4, 10):
            _, ticks, path = replay(i, 6, right="1")
            self.assertEqual(ticks, 104280)
            self.assertEqual(path[::3], (WORDS[i],)*3)
            self.assertEqual(path[2][1:] + "011", path[3])
        self.assertEqual(replay(14, 6, right="1")[2],
                         ("01011", "1011", "011", "11", "1", "", ""))


if __name__ == "__main__":
    unittest.main()
