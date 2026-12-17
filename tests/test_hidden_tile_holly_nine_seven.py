import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, MARK
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import pack_turn
from research.hidden_tile.holly_nine_seven.hidden_tile_holly_nine_seven import BOOKS, TICKS, replay, source
from research.general.orbits.orbits import EXE


class NineSevenTests(unittest.TestCase):
    def test_domain(self):
        for w, steps in (("0", 7), ("10", 7), ("0101", 7), ("211", 7), ("", -1)):
            with self.assertRaises(ValueError):
                replay(w, steps)
        with self.assertRaises(ValueError):
            pack_turn((), (), False)

    def test_source(self):
        expected = (3, 5, None, None, 0, 5, 7, None, None)
        visited = set()
        for w, halt in zip(BOOKS[0], expected):
            words = [w]
            for j in range(28):
                self.assertIn(words[-1], BOOKS[j%7])
                words.append(source(words[-1], j))
            visited.update(words)
            if halt is None:
                self.assertNotIn("", words)
                self.assertEqual(words[-1], w)
            else:
                self.assertEqual(words.index(""), halt)
                self.assertFalse(any(words[halt:]))
        self.assertEqual((len(visited), max(map(len, visited))), (25, 5))

    def test_scalar_empty(self):
        self.assertEqual(replay("", 0, backend="python").alarms, (ANCHOR,))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_starting_phases(self):
        for i, w in enumerate(BOOKS[0]):
            trace = replay(w, 1, right="11001")
            self.assertEqual(trace.words, (w, source(w, 0)))
            self.assertEqual(trace.phases[0], i)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_late_halt(self):
        halted = replay("101", 7)
        live = replay("111", 7, right="1010100")
        self.assertEqual(halted.words, ("101", "0100", "100", "0000", "000", "00", "0", ""))
        self.assertEqual(live.words[3], "00100")
        self.assertEqual(live.words[-1], "010")
        self.assertEqual(halted.alarms, (7*TICKS+ANCHOR,))
        self.assertEqual(live.alarms, ())
        self.assertEqual([j for j, (a, b) in enumerate(zip(halted.column, live.column)) if a != b],
                         [7*TICKS+MARK])
        self.assertEqual(live.column[:5000], live.column[7*TICKS:7*TICKS+5000])


if __name__ == "__main__":
    unittest.main()
