import unittest

from research.forward_loom.recall.forward_loom_recall import Report, data, prepare, replay, script, tag


class RecallTests(unittest.TestCase):
    def test_case(self):
        self.assertEqual(replay(), Report(378, 380, 224, 240, 1468,
                                          85, 128, 1724, 862, True))

    def test_timing(self):
        self.assertEqual(replay(0, 0, 118), Report(18, 20, 24, 40, 178,
                                                   52, 74, 327, None, False))
        self.assertEqual(replay(0, 0, 55).gap, 203)

    def test_input(self):
        for a in range(6):
            for d in range(6):
                x, y = [script(data(a, d, b), 32) for b in (1, 0)]
                self.assertEqual([i for i, (u, v) in enumerate(zip(x, y)) if u != v],
                                 [40*a+24])
                self.assertEqual(tag(a, d, 1), tag(a, d, 0)+2)
        with self.assertRaises(ValueError):
            prepare(0, -1, 5)


if __name__ == "__main__":
    unittest.main()
