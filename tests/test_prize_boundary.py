import unittest

from prize_boundary import advance, check_alternation, check_hits, check_window, decode, from_response
from prize_gaps import accepts_response


def direct_response(start, count):
    """Test each low/high pair explicitly, without trace inversion."""
    z = start
    result = []
    for _ in range(count):
        result.append("0" if z & 1 else "1")
        z = advance(z)
        if not z & 1:
            return None
        z = advance(z)
    return "".join(result)


class PrizeBoundary(unittest.TestCase):
    def test_sharp_window(self):
        result = check_window()
        self.assertEqual((result.samples, result.prefixes), (41, 986))
        self.assertEqual(result.minimum, 10280866597)
        # Reconstruct the two Lean witnesses as physical rows. Number
        # both rays from the nearest neighbor, starting at bit zero.
        for left, right, width, length in ((result.minimum, 15858, 34, 41),
                                           (4785733953, 4624, 33, 40)):
            row = (right << 42) | sum(((left >> j) & 1) << (40-j) for j in range(40))
            self.assertEqual(left.bit_length(), width)
            for t in range(length):
                self.assertEqual((row >> 41) & 1, t % 2)
                row = (row << 1) ^ (row | (row >> 1))
            self.assertNotEqual((row >> 41) & 1, length % 2)

    def test_forcing_identity(self):
        for z in range(128):
            for c in (0, 1):
                for r in (0, 1):
                    row = {0: c, 1: r}
                    for j in range(7):
                        row[-1-j] = (z >> j) & 1

                    def update(i):
                        return row.get(i-1, 0) ^ (row.get(i, 0) | row.get(i+1, 0))

                    expected = sum(update(-1-j) << j for j in range(8))
                    self.assertEqual(expected, advance(z) ^ (c & update(0)))

    def test_decode(self):
        for z in range(1 << 10):
            x, heads = z, 0
            for size in range(11):
                self.assertEqual(decode(heads, size), z % (1 << size))
                heads |= (x & 1) << size
                x = advance(x)

    def test_response_order(self):
        for value in range(256):
            word = format(value, "08b")
            z = from_response(word)
            self.assertEqual(direct_response(z, 8), word)
            self.assertLess(z, 1 << 16)

    def test_filter_vs_exhaustive(self):
        for pairs, extra, width in ((4, 0, 3), (5, 2, 7), (6, 5, 8)):
            result = check_alternation(pairs, extra, width)
            prefixes = odd = 0
            survivors = set()
            for z in range(1, 1 << (2*pairs)):
                word = direct_response(z, pairs)
                if word is None or not accepts_response(word, width):
                    continue
                prefixes += 1
                longer = direct_response(z, pairs+extra)
                if longer is not None:
                    odd += 1
                    if accepts_response(longer, width):
                        survivors.add(z)
            self.assertEqual(result.prefixes, prefixes)
            self.assertEqual(result.odd_tick_survivors, odd)
            self.assertEqual(result.survivors, len(survivors))
            if survivors:
                self.assertIn(result.first_survivor, survivors)
            else:
                self.assertIsNone(result.first_survivor)

    def test_inclusive_hit_limit(self):
        self.assertEqual(check_hits(1, 5).first_survivor, 1)
        self.assertIsNone(check_hits(1, 6).first_survivor)
        result = check_hits(8, 27)
        self.assertEqual((result.checked, result.latest, result.witness), (255, 27, 171))
        self.assertIsNone(result.first_survivor)

    def test_invalid(self):
        for word in ("", "01x"):
            with self.assertRaises(ValueError):
                from_response(word)
        with self.assertRaises(ValueError):
            check_hits(0, 1)
        with self.assertRaises(ValueError):
            check_alternation(2, -1)
