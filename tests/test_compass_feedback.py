import unittest

from research.compass.overview.compass import stock
from research.compass.feedback.compass_feedback import control, replay


class CompassFeedbackTest(unittest.TestCase):
    def test_gate(self):
        for q in (0, 1):
            for switch in (0, 1):
                for more in (0, 1):
                    for change in (False, True):
                        data = list(replay(switch, q, 9*q+3+more, '00101', flip=change))
                        expected = [1, 2, 3, 0, 0, 1] if switch ^ more ^ change else [0, 0, 0, 1, 2, 0]
                        self.assertEqual([k for _, _, k, _, _ in data], expected)

    def test_tail(self):
        program = control(1, 0, '1')
        wide = control(1, 0, '1', len(program)+240)
        self.assertEqual(wide[:len(program)], program)
        self.assertEqual(wide[len(program):], bytes(stock(43-i) for i in range(len(program), len(wide))))


if __name__ == "__main__":
    unittest.main()
