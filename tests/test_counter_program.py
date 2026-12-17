import unittest

from research.general.control.counter_program import Stage, encode, replay


class TestCounterProgram(unittest.TestCase):
    def test_input_bit(self):
        ss = [Stage("-", "+"), Stage("+", "")]
        self.assertEqual(encode(ss, 0).data[:-16], encode(ss, 1).data[:-16])
        for b in (0, 1):
            rows = list(replay(ss, b, right="1011"))
            self.assertEqual([r[4] for r in rows], [1-b, 1-b])
            self.assertEqual([r[5]-r[0] for r in rows], [-36*b, -36*b])

    def test_late_arrival(self):
        ss = [Stage("+", "+"), Stage("-", "+")]
        rows = list(replay(ss, 1))
        self.assertEqual(rows[0][5], rows[0][0]+36)
        self.assertEqual(rows[1][4], 0)
        self.assertEqual(rows, list(replay(ss, 1, backend="python")))

    def test_empty(self):
        self.assertEqual(list(replay([])), [])
        self.assertEqual(encode([]).start, 0)
        with self.assertRaises(ValueError):
            list(replay([Stage("-", "")]))
