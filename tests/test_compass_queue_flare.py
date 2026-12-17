"""Independent cone checks of a live two-tick contact and the fixed alarm."""

from unittest import TestCase

from research.compass_queue.overview.compass_queue import header
from research.compass_queue.flare.compass_queue_flare import LEFT, bit, encode, point, replay, scan, site, spacer, wire
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Program, Row


class TestQueueFlare(TestCase):
    p = Program(("",))

    def test_background(self):
        self.assertEqual(len(LEFT), 143)
        x = Row("", site(0)+4, LEFT, LEFT[::-1])
        for t, row in enumerate(x.cone(-2, 140, 11)):
            self.assertEqual("".join(map(str, row)),
                             "".join(bit(47+i-site(0)+39*t) for i in range(-2, 141)))
            self.assertNotEqual(row[:4], (0, 0, 1, 1))

    def test_aperture(self):
        # These 11 free bits exhaust the light cone of the two samples.
        quiet = 0
        for v in range(1 << 11):
            x = 8+16*v
            for t in range(11):
                prev = x
                x = ((x << 1) | int(bit(46+39*t))) ^ (x | (x >> 1))
            self.assertEqual(x & 15 == 8, bool(prev & x & 8))
            quiet += x & 15 == 8
        self.assertEqual(quiet, 336)

    def test_wire(self):
        for n, r in ((0, 0), (1, 2), (11, 5)):
            for w in ("", "0", "1"):
                pin, report = wire(self.p, w, n=n, r=r)
                self.assertEqual(pin, int(w != "1"))
                self.assertEqual(report.low, None if pin else 21+26*r)
                self.assertEqual(report.alarm, None if pin else 26*(n+10+11*r))

    def test_single_cell_and_chain(self):
        n, r = 1, 4
        v = spacer(n, r)
        self.assertEqual([i for i, b in enumerate(v) if b != bit(51+i)], [len(v)-2])
        quiet, _ = encode(self.p, "0", n, 1, v)
        i = point(n, r)-quiet.start
        self.assertEqual(quiet.data[i], "1")
        active = Row(quiet.data[:i]+"0"+quiet.data[i+1:], quiet.start, LEFT)
        for j in range(r+1):
            a = n+11*j
            self.assertEqual(scan(quiet, a, 1600).low, None)
            observed = scan(active, a, 1600)
            self.assertEqual(observed.low, 21+26*(r-j))
            self.assertEqual(observed.alarm, 26*(n+10+11*r))

    def test_unqualified_low(self):
        # The empty source has no commands. The bare hardware still triggers.
        x, _ = encode(self.p, "")
        self.assertEqual(scan(x, 0, 72, "python").low, 4)
        self.assertIsNone(scan(x, 0, 72, "python").alarm)
        self.assertEqual(scan(x, 0, 73, "python").alarm, 73)
        self.assertEqual(scan(x, 0, 73).alarm, 73)

    def test_retained_taps(self):
        p = Program(("0",))
        board = Board(0, header(p))
        for r in (0, 1):
            v = spacer(0, r)
            x, _ = encode(p, "1", 0, 2, v)
            self.assertEqual(cone(x, 9, 13), "0001")
            _, events, taps = replay(p, "1", 0, 2, v, 3)
            self.assertEqual([e.head.bit for e in events], ["1", "0", None])
            self.assertEqual([e.end for e in events], [2112, 3648, 15936])
            for j in range(3):
                self.assertEqual(taps[j], -board.distance(j))

    def test_reject(self):
        for n, r in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                spacer(n, r)
        with self.assertRaises(ValueError):
            encode(self.p, "", k=-1)
        with self.assertRaises(ValueError):
            encode(self.p, "", payload="012")
        with self.assertRaises(ValueError):
            scan(Row(""), 0, -1)
        with self.assertRaises(ValueError):
            replay(self.p, "", steps=0)
