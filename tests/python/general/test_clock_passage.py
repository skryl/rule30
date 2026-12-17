"""Ordinary-site checks for the arithmetic limits and the three infinite clocks."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from research.general.clock_passage import clock_passage as clock


def scalar(width, seed, phase, ticks):
    """One ordinary Rule 30 tick, then discard the departing west site."""
    row = [(seed >> i) & 1 for i in range(width)]
    for t in range(ticks):
        pair = clock.boundary(phase + t)
        row.extend([pair & 1, pair >> 1])
        row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
    return sum(bit << i for i, bit in enumerate(row))


class ClockPassage(unittest.TestCase):
    def test_varying_width(self):
        for period, width, seed, extra in clock.examples():
            n, witness = clock.longest(period, width, seed)
            self.assertEqual(n, extra)
            self.assertEqual(witness >> n, seed)
            self.assertEqual(scalar(width+n, witness, 17, period), witness)

    def test_invalid(self):
        for seed in range(24, 28):
            with self.assertRaises(ValueError):
                clock.longest(68, 5, seed)
        with self.assertRaises(RuntimeError):
            clock.longest(68, 6, 36, cutoff=10)

    def test_edges(self):
        for period in (2, 4):
            for a in range(1 << period):
                for b in range(1 << period):
                    expected = []
                    for c in range(1 << period):
                        rotated = (c >> 1) | ((c & 1) << (period - 1))
                        if rotated == c ^ (a | b):
                            expected.append(c)
                    self.assertEqual(set(expected), set(clock.candidates(a, b, period)))

    def test_cycle(self):
        self.assertEqual(clock.check_paths(), [(83, 1128, 1475, 35),
                                               (122, 3855, 1475, 35),
                                               (229, 392, 1, 1)])
        for first, entry, length, bits in clock.paths():
            width = entry + length
            self.assertEqual(scalar(width, bits, 0, 68), bits)
            delta = scalar(width, bits, 0, 34) ^ bits
            self.assertEqual(width - delta.bit_length() + 1, first)
            if length == 1:
                self.assertEqual(delta & 3, 0)

    @unittest.skipUnless(os.getenv("CLOCK_PASSAGE_FULL") == "1", "large graph search")
    def test_full_graph(self):
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp, "continuations")
            source = Path(clock.__file__).with_name("continuations.cpp")
            subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", str(source),
                            "-o", str(binary)], check=True)
            for literal in (False, True):
                run = subprocess.run([str(binary)] + (["--literal"] if literal else []),
                                     capture_output=True, text=True, check=True)
                count = 61_340_912 if literal else 61_328_273
                self.assertIn(f"visited {count},", run.stderr)
                self.assertIn("doubled branch points 0", run.stderr)
                expected = [(83, 1045+literal, 1475), (122, 3733+literal, 1475),
                            (229, 163+literal, 1)]
                self.assertEqual(clock.read_graph(run.stdout.splitlines()),
                                 (literal, 7313+9*literal, 6417+3*literal, expected))


if __name__ == "__main__":
    unittest.main()
