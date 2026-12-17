import unittest

from research.march.toggle.march_toggle import install, replay


class ToggleTests(unittest.TestCase):
    def test_all_gates_and_interventions(self):
        for i in range(64):
            g, a, b = hex(i >> 2)[2:], i >> 1 & 1, i & 1
            _, clean, controls = replay(g, a, b)
            _, changed, other = replay(g, a, b, toggle=0)
            self.assertEqual(other, controls)
            self.assertEqual(int(clean[-1], 2) ^ int(changed[-1], 2), 1)

    def test_forever_program_prefix(self):
        self.assertEqual(replay("c", 0, 0, 8, 1)[1:],
                         (["00"]+["10", "01", "11", "00"]*2, [0, 1]*4))
        paths = [replay("c639", a, b, 5)[1] for a in [0, 1] for b in [0, 1]]
        self.assertTrue(all(len(set(s)) == 4 for s in zip(*paths)))
        for i in range(2):
            self.assertEqual(replay("60f", 1, 0, 3, 1, toggle=i)[1:],
                             replay("60f", 1, 0, 3, 1, "python", toggle=i)[1:])

    def test_common_controls(self):
        x = install("bd", 0, 0, 3, 4)
        y = install("bd", 1, 1, 3, 4)
        self.assertEqual([j for j in range(x.start, 24) if x[j] != y[j]], [11, 12])
        for args in [("", 0, 1), ("3", 0, 2)]:
            with self.assertRaises(ValueError):
                replay(*args)
