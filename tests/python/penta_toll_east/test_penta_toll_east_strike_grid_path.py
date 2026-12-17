"""Exact startup cones and both calendars for Cadence.Reader."""

import itertools
import unittest

from research.penta_toll_east.strike_grid_path.penta_toll_east_strike_grid_path import (
    RETURN, acquire, axis, cell, code, date, opening, parse, scatter,
    scheduled, site, starts, synced_site,
)
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import BELL_PACKET, PACKETS, bits
from research.general.rule30.rule30 import Row


class Path(unittest.TestCase):
    def test_sparse(self):
        for z in range(128):
            w = code(z)
            self.assertEqual(parse(w+"10110"), z)
            self.assertIsNone(parse(w[:-1]))
            data = scatter(w)
            self.assertEqual(len(data), cell(len(w)))
            for i, b in enumerate(w):
                self.assertEqual(data[cell(i)], b)
                self.assertNotIn("1", data[cell(i)+1:cell(i)+6*i+1])
                if i % 2 == 0 and b == "0":
                    self.assertLess(z, 2**(i//2))
        self.assertEqual(code(0), "0")

    def test_raw_header(self):
        for z in (0, 1, 2, 6, 27, 64, 189):
            w = opening(z, "101001110", west="1101010")
            self.assertEqual(w, code(z))
            self.assertEqual(parse(w), z)

    def test_schedules(self):
        for j, e, t, cut in itertools.product(
                (-30, -3, 0, 4, 18), (0, 2, 17, 33), (0, 1, 9, 370), (0, 62, 1024)):
            a, b = scheduled(j, e, t, cut), date(j, e, t, cut)
            for u in (a, b):
                self.assertGreater(u, cut)
                self.assertGreaterEqual(u, t)
                self.assertEqual((u-t) % (1 << e), 0)
                self.assertEqual(axis(u), j)
            self.assertNotEqual(a % 3, 0)
            self.assertEqual(site(a), a+j)
            self.assertEqual(b % 7, 5)
            self.assertEqual(synced_site(b, None), b+j)

    def test_clock_contact(self):
        for packet in BELL_PACKET:
            row = Row(bits(PACKETS[packet], 8))
            self.assertEqual(list(row.cone(1, 1, 1)), [(1,), (1,)])
        for r in range(16):
            t = RETURN << r
            self.assertTrue(starts(t))
            self.assertFalse(starts(t-1))
            self.assertFalse(starts(t+1))
            self.assertEqual(synced_site(t, None), 1)
            self.assertEqual(synced_site(t+1, None), 1)
            self.assertEqual(synced_site(t-1, {RETURN-1: -7000000}), -7000000)
            self.assertEqual(synced_site(t+2, {2: -8000000}), -8000000)

    def test_acquisition(self):
        # A synthetic fragment starts just inside a previous marker.
        # All unreserved data slots are high, the worst case for extra pairs.
        cut = RETURN+1
        a = 2*RETURN-cut
        b = 4*RETURN-cut
        word = bytearray(b"0"*(b+2))
        for residue in (3, 5):
            start = (residue-cut) % 7
            word[start::7] = b"1"*len(range(start, len(word), 7))
        word[0] = ord("1")
        word[a:a+2] = word[b:b+2] = b"11"
        self.assertIsNone(acquire(word[:-1].decode()))
        self.assertEqual(acquire(word.decode()), cut)
