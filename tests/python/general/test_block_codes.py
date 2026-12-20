"""Cross-check cut orientation, ordinary spacetime and the complete Lean tables."""

from itertools import product
import random
import unittest

from research.general.block_codes import block_codes as b


def ordinary(row, ticks):
    """Trim one ordinary site from each side at every step."""
    for _ in range(ticks):
        row = [x ^ (y | z) for x, y, z in zip(row, row[1:], row[2:])]
    return row


class BlockCodes(unittest.TestCase):
    def test_east_to_west(self):
        # The nearest east bit changes two west bits. Its neighbour changes one.
        self.assertEqual(b.cross(0, 1, 1), 3)
        self.assertEqual(b.cross(0, 2, 1), 1)
        for x, y in product(range(4), repeat=2):
            self.assertEqual(b.cross(x, y, 1) & 1, (x & 1) ^ int(y != 0))

    def test_cones(self):
        rng = random.Random(30)
        for tick in (1, *b.CLOCKS):
            for _ in range(25):
                # Output site i+t depends on initial sites i through i+2t.
                row = [rng.randrange(2) for _ in range(12 + 2*tick)]
                west = sum(x << i for i, x in enumerate(reversed(row[:12])))
                east = sum(x << i for i, x in enumerate(row[12:]))
                actual = b.cross(west, east, tick)
                expect = ordinary(row, tick)
                self.assertEqual([(actual >> i) & 1 for i in reversed(range(12))], expect)

    def test_example(self):
        self.assertEqual(b.violation(["000", "101"], 1), (("000", "101"), "011"))
        self.assertIsNone(b.violation(["00", "10", "01", "11"], 2))
        for invalid in ([], [""], ["01", "110"], ["3"]):
            with self.assertRaises(ValueError):
                b.violation(invalid, 1)

    def test_small_alphabets(self):
        for width in (1, 2, 3):
            words = [f"{i:0{width}b}" for i in range(1 << width)]
            for subset in range(3, (1 << len(words)) - 1, 2):
                tiles = [w for i, w in enumerate(words) if (subset >> i) & 1]
                for tick in (1, 2):
                    example, out = b.violation(tiles, tick)
                    self.assertNotIn(out, tiles)
                    cone = [int(c) for c in "".join(example)]
                    self.assertEqual("".join(map(str, ordinary(cone, tick)[:width])), out)

    def test_blank_pair(self):
        # For t = m the eastward grid has moved exactly one whole block.
        self.assertIsNone(b.violation(["0", "1"], 1))
        for m in range(2, 11):
            for v in range(1, 1 << m):
                tiles = ["0" * m, f"{v:0{m}b}"]
                example, out = b.violation(tiles, m)
                self.assertEqual(len(example), 3)
                self.assertNotIn(out, tiles)
                self.assertEqual(ordinary(list(map(int, "".join(example))), m),
                                 list(map(int, out)))

    def test_multiple_of_32(self):
        zero, one = "0" * 32, "1" + "0" * 30 + "1"
        self.assertEqual(b.violation([zero, one], 32),
                         ((zero, zero, one), "11001000111001111000111101000100"))

    def test_certificate(self):
        self.assertEqual(len(b.leading_states()), 8)
        self.assertEqual([b.depth(t) for t in b.CLOCKS], [3, 4, 6, 7])
        self.assertEqual(b.render(), b.SURVEY.read_text(encoding="utf8"))


if __name__ == "__main__":
    unittest.main()
