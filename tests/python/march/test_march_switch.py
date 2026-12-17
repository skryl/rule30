import unittest

from research.march.switch.march_switch import install, replay


class SwitchTests(unittest.TestCase):
    def test_all_gates_and_interventions(self):
        for i in range(64):
            g, a, b = hex(i >> 2)[2:], i >> 1 & 1, i & 1
            _, clean, controls = replay(g, a, b)
            _, changed, other = replay(g, a, b, toggle=0)
            self.assertEqual(other, controls)
            self.assertEqual({clean[-1], changed[-1]}, {"00", "10" if b else "01"})

    def test_forever_program_prefix(self):
        self.assertEqual(replay("3", 0, 0, 12, 1)[1:],
                         (["00"]+["01", "10", "00"]*4, [0, 0, 1]*4))
        for i in range(3):
            self.assertEqual(replay("60f", 1, 0, 4, 2, toggle=i)[1:],
                             replay("60f", 1, 0, 4, 2, "python", toggle=i)[1:])

    def test_common_controls(self):
        x = install("bd", 0, 0, 3, 4)
        y = install("bd", 1, 1, 3, 4)
        self.assertEqual([j for j in range(x.start, 24) if x[j] != y[j]], [11, 12])
        for args in [("", 0, 1), ("3", 0, 2)]:
            with self.assertRaises(ValueError):
                replay(*args)
