import unittest

from research.general.nor_handoff.nor_handoff import links


class TestNorHandoff(unittest.TestCase):
    def test_unedited(self):
        event, = links(1)
        self.assertEqual((event.tick, event.address), (803, -1046))
        self.assertEqual((event.first, event.intermediate, event.used), (0, 1, 1))
        self.assertEqual(event.result, (0, 1))
        self.assertEqual(event.answers, (1, 0))

    def test_same_destination(self):
        early, e_next = links(2, {0: (True, 1, 1, 1)})
        late, l_next = links(2, {0: (False, 1, 1, 1)})
        self.assertEqual(early.result, (1, 0))
        self.assertEqual(early.result, late.result)
        self.assertEqual(early.intermediate, 0)
        self.assertEqual(late.intermediate, 1)
        self.assertEqual(e_next, l_next)

    def test_whole_history(self):
        changes = {i: (i >> 3, i >> 2 & 1, i >> 1 & 1, i & 1) for i in range(16)}
        for event in links(17, changes):
            early, x, y, s = changes.get(event.index, (1, 1, 1, 0))
            self.assertEqual(event.first, s if early else 0)
            self.assertEqual(event.original, (1, 1))
            self.assertEqual(event.used, 1 - s)
            self.assertEqual(event.result, (x ^ (1 - s), y ^ s))
            self.assertEqual(event.answers, (x ^ s, y ^ (1 - s)))


if __name__ == "__main__":
    unittest.main()
