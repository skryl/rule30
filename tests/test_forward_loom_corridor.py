import unittest

from research.forward_loom.corridor import forward_loom_corridor as corridor
from research.general.rule30.rule30 import Row, words


class LoomCorridor(unittest.TestCase):
    def test_literal_controls(self):
        for n in range(1, 12):
            base = corridor.encode("0"*n)
            for j in range(n):
                row = corridor.encode("0"*j+"1"+"0"*(n-j-1))
                self.assertEqual((row.left, row.start, row.right),
                                 (base.left, base.start, base.right))
                changed = [i for i, (x, y) in enumerate(zip(row.data, base.data))
                           if x != y]
                self.assertEqual(changed, [141*(j//2)+68+3*(j % 2)])

    def test_all_short(self):
        for data in words(5):
            result = corridor.replay(data)
            self.assertEqual(result.width, 141*((len(data)+1)//2))
            self.assertEqual(result.mark is None, "1" not in data)
        self.assertEqual(corridor.replay("01", backend="python").spatial, 423)

    def test_first_generated_mark(self):
        for k in range(4):
            for charge in ("01", "10", "11"):
                data = "00"*k+charge+"11"*(3-k)
                result = corridor.replay(data)
                self.assertEqual(result.mark, 6*(4+k)+2)
                self.assertEqual(result.spatial, 282*(4+k)+141)
                self.assertEqual(result.temporal, result.spatial)
        self.assertIsNone(corridor.replay("00"*4).temporal)

    def test_unrestricted_wake(self):
        for charge in ("01", "10", "11"):
            row = corridor.encode("00"*3+charge)
            for wake in ("", "1"*250, "11100010"*40):
                other = Row(row.data[:-69]+wake, row.start, row.left, "010")
                result = corridor.inspect(other, 2115)
                self.assertEqual(result[-2:], (2115, 2115))

    def test_silent_collapse(self):
        for data in ("", "0", "0000", "0"*19):
            row = corridor.encode(data)
            self.assertEqual(row.data, corridor.PERIOD*len(corridor.pairs(data)))
            self.assertEqual(row.start, len(row.data))

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            corridor.replay("012")
