import unittest

from research.forward_loom.rejoin.forward_loom_rejoin import Result, controls, replay


class RejoinTests(unittest.TestCase):
    def test_writes(self):
        self.assertEqual(replay("0000111"), (Result(None, None, 4, 1188),
                                           Result(421, 1858, 0, 3690)))

    def test_first(self):
        self.assertEqual([s.gap for s in replay("")], [None, 1778])
        self.assertEqual([s.gap for s in replay("0")], [1798, None])

    def test_mixed(self):
        self.assertEqual([s.gap for s in replay("110")], [1838, 1778])
        self.assertEqual([s.gap for s in replay("001010")], [1858, 1818])

    def test_same_control(self):
        x, y = [controls(b, "10110") for b in (0, 1)]
        self.assertEqual([i for i, (u, v) in enumerate(zip(x, y)) if u != v], [224])
        self.assertEqual(x[1468:1758], controls(1, "")[1468:1758])


if __name__ == "__main__":
    unittest.main()
