"""Compare the prefix masks against an independent forward enumeration."""

import itertools
import unittest

from prize_gaps import (
    OVERLAP,
    GapMasks,
    accepts_response,
    four_guard,
    four_invariant,
    overlap_possible,
    response_prefixes,
)


def forward_words(width: int, length: int) -> set[str]:
    """A tuple is ordered from the near neighbor to the exterior."""
    def step(row, left, right):
        extended = (left,) + row + (right,)
        return tuple(
            a ^ (b | c)
            for a, b, c in zip(extended, extended[1:], extended[2:])
        )

    states = {(row, "") for row in itertools.product((0, 1), repeat=width)}
    for _ in range(length):
        states = {
            (step(step(row, 0, first), 1, second), word + str(row[0]))
            for row, word in states
            for first, second in itertools.product((0, 1), repeat=2)
        }
    return {word for _, word in states}


class AlternatingGaps(unittest.TestCase):
    def test_exterior_choices(self):
        for width in (1, 3, 5, 7):
            possible = forward_words(width, 7)
            prefixes = list(response_prefixes(7, width))
            self.assertEqual(set(prefixes), possible)
            self.assertEqual(len(prefixes), len(possible))
            for bits in itertools.product("01", repeat=7):
                word = "".join(bits)
                self.assertEqual(accepts_response(word, width), word in possible)

    def test_empty_and_invalid(self):
        self.assertEqual(list(response_prefixes(0)), [""])
        self.assertTrue(accepts_response(""))
        with self.assertRaises(ValueError):
            accepts_response("2")
        with self.assertRaises(ValueError):
            list(response_prefixes(-1))
        with self.assertRaises(ValueError):
            list(response_prefixes(1, 0))

    def test_five_four_threshold(self):
        table = GapMasks(17)
        target = table.avoid(5, 4)
        self.assertEqual(table.size - table.wait(target, 28).bit_count(), 12)
        self.assertEqual(table.wait(target, 29), table.full)

    def test_overlapping_prefixes(self):
        self.assertEqual(len(OVERLAP), 24)
        self.assertFalse(overlap_possible(OVERLAP))
        self.assertTrue(overlap_possible(OVERLAP[1:]))
        self.assertTrue(overlap_possible(OVERLAP[:-1]))
        table = GapMasks(13)
        self.assertEqual(four_guard(table), table.full)

    def test_four_invariant(self):
        table = GapMasks(13)
        safe, depth = four_invariant(table)
        self.assertEqual((safe.bit_count(), depth), (5935, 7))
        self.assertEqual(safe & table.back(safe), safe)
        for gap, delay in ((3, 1), (5, 14)):
            entry = table.gap(gap, table.low | table.back(safe))
            self.assertNotEqual(table.wait(entry, delay-1), table.full)
            self.assertEqual(table.wait(entry, delay), table.full)
