import unittest

from research.general.grid_revisit import grid_revisit_majority_trail as t


class TrailTest(unittest.TestCase):
    def test_all_transitions(self):
        # Order-five de Bruijn word starting at an empty register.
        data = "01000110010100111010110111110000"
        source = "0000"+data
        edges = [source[i:i+5] for i in range(len(data))]
        self.assertEqual(len(set(edges)), 32)
        row = t.load(data)
        self.assertEqual(row, t.prepare(data))
        self.assertEqual(len(row.data), 452+76*len(data))
        self.assertEqual("".join(str(row[t.pin(i)]) for i in range(len(data))), data)
        _, words = t.observe(row, len(data))
        self.assertEqual(words, ["0000"]+[edge[1:] for edge in edges])

    def test_blank(self):
        self.assertEqual(t.observe(t.load(""), 0, "python"), ("python", ["0000"]))


if __name__ == "__main__":
    unittest.main()
