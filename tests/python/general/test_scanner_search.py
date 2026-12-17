import unittest

from research.general.scanner_search import scanner_search as scan
from research.compass.scanner.compass_scanner import next_word, start


class ScannerSearchTest(unittest.TestCase):
    def test_table(self):
        words = scan.read_table()
        self.assertEqual(len(set(words)), 4096)
        self.assertEqual(len(words), 4096)
        self.assertGreaterEqual(min(words), 0)
        self.assertLess(max(words), 1 << 18)
        self.assertEqual(scan.render(words), scan.TABLE.read_text())
        self.assertEqual(words[:2], [68012, 19449])
        self.assertEqual(words[0x534], 2207)

    @unittest.skipUnless(scan.EXE.is_file(), "build scanner_search first")
    def test_partial_search(self):
        # First witnesses of a short prefix also appear among the first
        # witnesses for its longer extensions.
        table = scan.read_table()
        first = [min(table[i:i+256]) for i in range(0, 4096, 256)]
        for backend in ("auto", "scalar"):
            for count in (80, max(first)+9):
                _, tested, words = scan.search(4, count, backend)
                self.assertEqual(tested, min(count, max(first)+1))
                self.assertEqual(words, [x if x < count else None for x in first])

    def test_unedited_replay(self):
        table = scan.read_table()
        for target in (0, 1, 0x534, 0x890, 0xDA3, 0xFFF):
            w = table[target]
            seen = scan.observe(w, 12)[1]
            self.assertEqual(seen, f"{target:012b}")
            state = start(w)
            for bit in seen:
                state, out = next_word(state)
                self.assertEqual(int(bit), out)

    def test_reject_incomplete(self):
        for bad in ([1, 3, 4], [1, 3, 3, 4]):
            with self.assertRaises(ValueError):
                scan.verify(bad, 2)


if __name__ == "__main__":
    unittest.main()
