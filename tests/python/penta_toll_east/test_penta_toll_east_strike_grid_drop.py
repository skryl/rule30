"""Causal one-cell calibration and bounded startup replay."""

import itertools
import unittest

from research.penta_toll_east.strike_grid_drop.penta_toll_east_strike_grid_drop import (
    MARK, acquire, depth, fetch, glide_depth, glide_origin, origin, pause,
    raw_witness, record, site, span, visit, witness,
)
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import BELL_PACKET, PACKETS, UNIT, bits
from research.penta_toll_east.strike_grid_needle.penta_toll_east_strike_grid_needle import forbidden
from research.penta_toll_east.strike_grid_path.penta_toll_east_strike_grid_path import log2
from research.general.rule30.rule30 import Row


class Causal(unittest.TestCase):
    def test_witness(self):
        self.assertEqual(witness(), MARK)
        for packet in PACKETS:
            self.assertEqual(raw_witness(bits(packet, 8)), MARK)
        self.assertTrue({MARK[:5], MARK[3:]} <= forbidden())
        # Even boundary packets differ from all odd boundary packets.
        for even, odd in itertools.product((0, 3), (1, 2)):
            self.assertNotEqual(PACKETS[BELL_PACKET[even]], PACKETS[BELL_PACKET[odd]])

    def test_speed(self):
        for t in range(5000):
            self.assertIn(site(t+1)-site(t), (0, 1))
            self.assertIn(glide_depth(t+1)-glide_depth(t), (0, 1))
        for m in range(1, 200):
            t = pause(m)
            self.assertGreater(t, 2*pause(m-1))
            self.assertEqual(site(t), site(t-1))
            self.assertEqual([depth(t+i) for i in range(-4, 4)], [m-1]*4+[m]*4)
            for v in (t-2, t, (1 << (2*m+4))-1):
                self.assertIn(site(v+1)-site(v), (0, 1))
        with self.assertRaises(ValueError):
            depth(-1)

    def test_recurring_alignment(self):
        for q, h in ((19, 0), (19, 791), (20, 123456)):
            slots = 1 << (q-19)
            m = (1 << q)+h+70
            start = pause(m)-4
            # Reduce the huge dyadic delay before taking the raw sample.
            self.assertEqual(start-(1 << (2*m+4)), slots*UNIT+7)
            for i in range(8):
                coord = site(start+i)-(1 << (2*m+4)) + h
                self.assertEqual(coord, 7+i-70+int(i < 4))
        self.assertEqual(raw_witness(), MARK)

    def test_two_marks_same_orbit(self):
        # Small unmodified row with two actual marks. The full dates
        # are huge, but the relevant cones repeat after 16*4**m ticks.
        row = Row("111110110011100001", -17)
        dates = []
        for m in (9, 17):
            t = pause(m)-4
            dates.append(t)
            read = []
            for i in range(8):
                elapsed = t+i-(1 << (2*m+4))
                j = elapsed-depth(t+i)
                read.append(str(list(row.cone(j, j, elapsed))[-1][0]))
            self.assertEqual("".join(read), MARK)
        for cut in (0, 1, 32768, 3000000, dates[0]):
            self.assertEqual(origin(dates[0]-cut, dates[1]-cut), cut)

    def test_unknown_origin(self):
        for m, n in ((1, 3), (2, 5), (37, 100), (99, 100)):
            for cut in (0, 28, pause(m)-4):
                a, b = pause(m)-4-cut, pause(n)-4-cut
                self.assertEqual(origin(a, b), cut)
                if n <= 5:
                    word = "0"*a+MARK+"0"*(b-a-8)+MARK
                    self.assertIsNone(acquire(word[:-1]))
                    self.assertEqual(acquire(word), cut)
        with self.assertRaises(ValueError):
            origin(7, 7)

    def test_glide_grace(self):
        for k in range(1, 8):
            row = Row("1011", -k-3, left="1010")
            n = 1 << (k+1)
            full = record(row, n+1, glide=True)
            self.assertEqual(full, "0"*n+"1")
            for cut in range(1 << k):
                self.assertIsNone(glide_origin(full[cut:-1]))
                self.assertEqual(glide_origin(full[cut:]), (cut, k))

    def test_exact_trajectory(self):
        for word in ("00110", "00101", "10100", "11111", "00000"):
            row = Row(word, -4, left="101")
            w = record(row, 8300)
            g = record(row, 80, glide=True)
            for d in range(5):
                for t in range(25):
                    x = t-d
                    bit = list(row.cone(x, x, t))[-1][0]
                    self.assertEqual(int(w[visit(d, t)]), bit)
                    self.assertEqual(int(g[visit(d, t, glide=True)]), bit)
        with self.assertRaises(ValueError):
            record(Row("01", 0), 20)

    def test_bounded_startup(self):
        row = Row("111001", -5, left="101")
        w = record(row, 33000)
        for cut, d, t in itertools.product((0, 1, 3, 4, 17, 64), range(-1, 6), (0, 5, 40)):
            i = t-d
            j, b = fetch(row, cut, w[cut:], i, t)
            self.assertEqual(b, list(row.cone(i, i, t))[-1][0])
            if d >= log2(cut):
                self.assertEqual(j, visit(d, t)-cut)
                self.assertIsNone(fetch(row, cut, w[cut:cut+j], i, t))
            else:
                self.assertIsNone(j)
                if d >= 0:
                    self.assertLess(t % (1 << (d+1)), cut)

    def test_width(self):
        for program, entry in itertools.product((0, 1, 11), (0, 3)):
            lengths = [span(program, entry, u, 43) for u in range(35)]
            self.assertTrue(all(a < b for a, b in zip(lengths, lengths[1:])))
            self.assertEqual(len(set(lengths)), 35)
