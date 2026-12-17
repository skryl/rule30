import unittest

from research.general.tapped_mux.tapped_select import execute


class TestSelect(unittest.TestCase):
    def test_choices(self):
        for i in range(5):
            for start in (0, 24):
                events = list(execute(i, start))
                self.assertEqual(len(events), 8)
                self.assertEqual({r[3] for r in events}, {1, 2})
                self.assertEqual(len({r[-1] for r in events}), 1)
                for _, _, a, j, before, after, value, c in events:
                    self.assertEqual(j, c.destination(a))
                    self.assertEqual([p+1 for p in range(2) if before[p]!=after[p]], [j])
                    self.assertEqual(value, after[j-1] ^ (c.left if j == 1 else c.right))

    def test_chain(self):
        from research.general.tapped_mux.tapped_chain import chain
        self.assertEqual(list(chain(3)), [
            (46464, 47616, 0, 0, 2, 0),
            (47616, 52224, 2, 0, 4, 1),
            (52224, 70656, 4, 1, 6, 0),
            (70656, 95232, 6, 0, 7, 1)])
        for length in range(3):
            events = list(chain(length, 1, 12))
            self.assertEqual(len(events), length+1)
            self.assertEqual(events[-1][-2], 2+2*length)
