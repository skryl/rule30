from itertools import product
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.station.track_lyric_probe import (Book, Result, arithmetic, command, duration,
                               edge, mark, peel, replay, shift, visits)


def diagonal(raw):
    """Literal pair recurrence independent of the packed inverse columns."""
    prev = []
    for z in raw:
        out = [tuple(map(int, z))]
        for a, b in prev:
            out.append((out[-1][0] ^ (a | b), a))
        prev = out
    return max((j for j, (a, b) in enumerate(prev) if a | b), default=0)


class Probe(unittest.TestCase):
    def test_all_short_blocks(self):
        for length in range(1, 7):
            for pairs in product(("00", "01", "10", "11"), repeat=length):
                self.assertEqual(edge(pairs), diagonal(pairs))
        for bad in ([], ["0"], ["12"]):
            with self.assertRaises(ValueError):
                edge(bad)

    def test_depth(self):
        for h in (17889, 18401, 145889, 146913):
            self.assertFalse(mark(h))
        self.assertTrue(mark(51425))

    def test_shift(self):
        for n in range(1, 130):
            for k in (1, n//2+1, n):
                for h in (1, 8**n, 2*8**n):
                    self.assertEqual(peel(shift(k, n)+h), h)

    def test_actual_contacts(self):
        book = Book.make(Program(("0",)))
        row = encode(Program(("0",)), "1", "python")
        _, pairs = sample(row, [(t, 0, 2) for t in range(3649)], "python")
        # First small-panel write has length 1, so use full history
        # for the first visit and the rolling suffix for the last one.
        for t, r, h, expected in ((2112, 2112, 47, (1, 0)), (3648, 2304, 71, (2, None))):
            top = edge(pairs[t-r:t+1])
            self.assertEqual(2*top, t-row.start)
            self.assertEqual((2*top-2)//book.period, h)
            self.assertEqual(command(h), expected)

    def test_disjoint(self):
        _, count, results = replay(Program(("0",)), "1", 101952, "python")
        self.assertEqual(count, 1)
        self.assertEqual(results, [
            (34880, 18496, Result(17889, 47, 67072)),
            (101952, 67072, Result(51425, 71, None)),
        ])

    def test_horizon(self):
        program = Program(("1",))
        _, count, results = replay(program, "1", 35904, "python")
        self.assertEqual(count, 1)
        self.assertEqual(results, [(35904, 19520, Result(18401, 63, 778752))])
        self.assertEqual(list(visits(Book.make(program), ["00"]*19519, 1)), [])
        with self.assertRaises(ValueError):
            replay(program, "0", 10)
        with self.assertRaises(ValueError):
            list(visits(Book.make(Program(("",))), [], 1))

    def test_different_replies(self):
        book = Book.make(Program(("1",)))
        self.assertEqual(command(463), (1, 0))
        self.assertEqual(command(495), (1, 1))
        self.assertEqual(duration(book, 463), 525824)
        self.assertEqual(duration(book, 495), 6226432)

    def test_arithmetic(self):
        for header in ("0", "1", "1101", "000001"):
            for w in ("0", "01", "011100"):
                self.assertGreater(arithmetic(header, w, 96), 0)
        self.assertEqual(arithmetic("0111", "01101", 256), 256)
