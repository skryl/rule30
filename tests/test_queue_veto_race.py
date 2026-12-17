import unittest
from itertools import product

from research.queue_veto.race.queue_veto_race import ACCEPT, PAIRS, REJECT, board, race, replay, source, tick


class FirstWordRace(unittest.TestCase):
    def test_detector(self):
        for tail in ("", "1", "100100", "0001"*11, "0"*79):
            for suffix in (ACCEPT, REJECT):
                text = tail+suffix
                hits = [(text.find(w)+10, win) for w, win in ((ACCEPT, True), (REJECT, False))
                        if w in text]
                self.assertEqual(race(text), min(hits))
        for q, b in product((11, 12), "01"):
            self.assertEqual(tick(q, b), q)
        self.assertIsNone(race("0"*1000))

    def test_literal(self):
        for a, b in PAIRS:
            x = board(a, b)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (14, 25, 143, "0"))
            self.assertEqual((x.data[21], x.data[20]), (str(a), str(b)))
            self.assertEqual(x.data[:20]+x.data[22:], "01010010100000000011111")

    def test_generated_edits(self):
        times = iter([603, 823, 251, 251, 801, 405, 603, 603,
                      339, 339, 724, 273, 394, 394, 438, 537])
        for (a, b), (i, j) in product(PAIRS, PAIRS):
            active = not ((a ^ i) or (b ^ j))
            expected = (True, None, 3) if active else (False, 3, 8)
            self.assertEqual(source(a, b, i, j), expected)
            _, second, found, column = replay(a, b, i, j)
            self.assertEqual(second, (64, 98) if a ^ i else (32, 66))
            self.assertEqual(found, (next(times), active))
            if not (i or j or active):
                alias = {(0, 1): 1757, (1, 0): 2192, (1, 1): 1319}[a, b]
                self.assertEqual(column.find(ACCEPT)+10, alias)
                self.assertLess(found[0], alias)


if __name__ == "__main__":
    unittest.main()
