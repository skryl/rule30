from itertools import product
import unittest

from research.compass_bell.seven_order.compass_bell_aperture_seven_order import commands, offset
from research.compass_bell.seven_source.compass_bell_aperture_seven_source import binary


class OrderedCommands(unittest.TestCase):
    def test_direct_frame(self):
        scale = 3
        values = (2, 1, 0, 0, 1, 1, 0)
        prefix = [("kc", 2 if i % 2 == 0 else 0) for i in range(2 << scale)]
        row = binary(prefix+[("sc",)]+[("dc", 0, x, x) for x in values]+[("ec", 0)])
        for j, x in enumerate(values):
            self.assertEqual(row[offset(scale, 0, j+1, x)], 1)

    def test_ports(self):
        for a, b in product(range(2), repeat=2):
            seq = commands(4, a, b)
            self.assertEqual(len(seq), 56)
            self.assertEqual([c.phase for c in seq], 4*[c.phase for c in seq[:14]])
            self.assertEqual((seq[5].bit, seq[6].bit, seq[8].bit), (1-b, a & (1-b), 1-b))
            self.assertTrue(all(c.relative.bit_length() > 726 for c in seq))


if __name__ == "__main__":
    unittest.main()
