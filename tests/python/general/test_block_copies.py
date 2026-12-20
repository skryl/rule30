"""Compare the irregular recognizer with brute-force placements and raw Rule 30."""

import unittest

from research.general.block_codes.copies import (
    copies, exceptional, last_possible, replay, schedule, shortest, witness,
)
from research.general.block_codes.width import tiling
from research.general.orbits.orbits import EXE


def possible(width, limit):
    """Build every row from every word and every legal set of starts."""
    rows = set()
    for mask in range(1, 1 << limit, 2):
        positions = [i for i in range(limit) if mask >> i & 1]
        if any(b - a < width for a, b in zip(positions, positions[1:])):
            continue
        for word in range(1, 1 << width, 2):
            row = sum(word << i for i in positions)
            if row.bit_length() <= limit:
                rows.add(f"{row:b}"[::-1])
    return rows


class Disjoint(unittest.TestCase):
    def test_placements(self):
        for width in range(2, 11):
            allowed = possible(width, 9)
            for n in range(1, 512, 2):
                row = f"{n:b}"[::-1]
                result = copies(row, width)
                self.assertEqual(result is not None, row in allowed, (row, width))
                if result is not None:
                    tile, positions = result
                    rebuilt = sum(int(tile[::-1], 2) << i for i in positions)
                    self.assertEqual(rebuilt, n)

    def test_gaps(self):
        self.assertIsNone(tiling("1101111", 2))
        self.assertEqual(copies("0011011110", 2), ("11", (0, 3, 5)))
        self.assertIsNone(copies("111", 2))
        self.assertIsNone(copies("110111", 2))
        self.assertEqual(copies("10100010100", 4), ("1010", (0, 6)))
        self.assertEqual(shortest("0001"), ("10", (0,)))
        for row, m in (("", 2), ("000", 3), ("1", 1), ("x", 3)):
            with self.assertRaises(ValueError):
                copies(row, m)

    def test_only_two_exceptions(self):
        through = 256 if EXE.is_file() else 38
        engine, results = replay("1", range(through + 1))
        if EXE.is_file():
            self.assertNotEqual(engine, "python")
        exceptions = [(t, row, word, starts) for t, row, word, starts in results
                      if len(starts) > 1]
        self.assertEqual(exceptions, [
            (3, "1101111", "11", (0, 3, 5)),
            (7, "110111100111111", "11", (0, 3, 5, 9, 11, 13)),
        ])

    def test_optimal_seeds(self):
        for span in range(1, 85):
            seed = witness(span)
            last = last_possible(span)
            cutoff = span // 2 + (2 if span % 3 == 2 else 0)
            if cutoff < 17:
                self.assertIsNone(last)
                self.assertIsNone(seed)
                continue
            self.assertEqual(last, cutoff)
            self.assertEqual(len(seed), span)
            self.assertEqual(schedule(seed), range(17, last + 1))
            times = [17, last, last + 1]
            _, rows = replay(seed, times)
            self.assertEqual(rows, replay(seed, times, "python")[1])
            for t, row, word, starts in rows:
                self.assertEqual(len(starts), 2 if t <= last else 1, (span, t))
        with self.assertRaises(ValueError):
            witness(0)
        with self.assertRaises(ValueError):
            schedule("0")

    def test_all_exceptions(self):
        self.assertEqual(exceptional(32, 17), ("100"*10 + "11",))
        self.assertEqual(exceptional(35, 18), ("100"*11 + "11", "101110"*3 + "11000001110011001"))
        self.assertEqual(exceptional(35, 19), ("100"*11 + "11",))
        self.assertEqual(exceptional(35, 20), ())
        for span in range(27, 103):
            for tick in range(max(17, span//2 + 1), span//2 + 4):
                seeds = exceptional(span, tick)
                self.assertEqual(bool(seeds), (last_possible(span) or 0) >= tick)
                for seed in seeds:
                    self.assertEqual(len(seed), span)
                    self.assertIn(tick, schedule(seed))
                    _, ((_, _, word, starts),) = replay(seed, [tick])
                    self.assertEqual(len(starts), 2)
                    self.assertEqual(len(word), 2*tick - (2 if seed.startswith("100") else 1))
        for span, tick in [(35, 17), (0, 18), (1, 16)]:
            with self.assertRaises(ValueError):
                exceptional(span, tick)

    def test_schedule(self):
        for seed in ["1", "1011", "1" * 48, "101110" * 6 + "11000001110011001",
                     "100" * 19 + "11", "100" * 13 + "11" + "0"*70 + "100"*13 + "11",
                     ("1101" + "0"*39)*2 + "1101"]:
            predicted = schedule(seed)
            self.assertEqual(predicted, schedule(seed, "python"))
            _, rows = replay(seed, range(17, max(24, len(seed) // 2 + 5)))
            actual = [t for t, _, _, starts in rows if len(starts) > 1]
            self.assertEqual(list(predicted), actual, seed)

    def test_finite_seeds(self):
        for seed in ("111", "110101011", "1000010000001", "1000"*12 + "1"):
            t = max(17, (len(seed) + 4)//2 + 1)
            times = [0, t, t+1, t+20]
            _, results = replay(seed, times)
            self.assertEqual(results, replay(seed, times, "python")[1])
            for _, row, word, starts in results[1:]:
                self.assertEqual((word, starts), (row, (0,)))


if __name__ == "__main__":
    unittest.main()
