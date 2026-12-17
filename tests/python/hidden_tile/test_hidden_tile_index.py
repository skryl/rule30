from unittest import TestCase

from research.hidden_tile.index.hidden_tile_index import first_hit, install
from research.hidden_tile.overview.hidden_tile import WORDS


class IndexTests(TestCase):
    def test_independent_address(self):
        for word in ("0001", "1010", "1111"):
            tape = install(word)
            for k in range(len(word)):
                row = install(word, k)
                self.assertEqual((row.start, row.left, row.right),
                                 (tape.start, tape.left, tape.right))
                self.assertEqual([j for j in range(len(row.data)) if row[j] != tape[j]],
                                 [390*k + 137])

    def test_two_tick_selection(self):
        for word in ("100", "001", "101"):
            for k in range(len(word)):
                start = 390*k
                row = list(install(word, k).cone(start, start+389, 2))[-1]
                ordinary = list(map(int, WORDS[0]*4 + WORDS[int(word[k])]*2 + WORDS[0]*9))
                self.assertEqual([i for i, value in enumerate(row) if value != ordinary[i]],
                                 [135, 138, 139])

    def test_first_hit(self):
        for word in ("101", "010"):
            for k, letter in enumerate(word):
                t = 919+2652*k
                self.assertEqual(first_hit(install(word, k), t+20),
                                 t if letter == "1" else None)

    def test_blank_and_past_end(self):
        self.assertIsNone(first_hit(install("111"), 3000))
        self.assertIsNone(first_hit(install("1", 1), 4000))
        self.assertIsNone(first_hit(install("", 0), 1000))
        with self.assertRaises(ValueError):
            install("101", -1)
