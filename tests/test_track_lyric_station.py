import unittest

from research.compass_queue.overview.compass_queue import header
from research.compass.tally.compass_tally import Board, calibration
from research.general.rule30.rule30 import Program, words
from research.track_lyric.station.track_lyric_station import Clock, calibrate, read, replay


class Station(unittest.TestCase):
    def test_table(self):
        program = Program(("1",))
        board = Board(0, header(program))
        cal = calibrate(program, 3)
        self.assertEqual(sum(len(t.correction) for pair in cal.taps for t in pair), 438)
        self.assertLess(cal.horizon, 12*board.P*8**2)
        for k, pair in enumerate(cal.taps):
            for j, tap in enumerate(pair, 1):
                i = 3*k+j
                size = 1 << i
                self.assertEqual(len(tap.correction), size)
                for n in (0, 1, size-1, size, size+1, 2*size-1, 12928):
                    d = 2*size - n % (2*size)
                    self.assertEqual(tap.mask(n), calibration(
                        board.header, tap.date, 1+board.P*d+tap.date))
                    self.assertNotEqual(tap.mask(n), tap.mask(n+size))
                    self.assertEqual(tap.mask(n), tap.mask(n+2*size))

    def test_generated_low(self):
        prog = Program(("0",))
        cal = calibrate(prog, 3)
        r, contacts = replay(prog, "1", cal, "python")
        self.assertEqual([t.date for pair in cal.taps for t in pair],
                         [16, 24, 27, 29, 36, 37])
        self.assertEqual([x.raw for x in r], [(1, 1), (0, 0), (0, 0)])
        self.assertEqual([x.choice for x in r], ["1", "0", "empty"])
        self.assertEqual(r[1].before, Clock(1, 4))
        self.assertEqual(r[1].settled, Clock(33, None))
        self.assertEqual(r[2].settled, Clock(57, None))
        self.assertEqual(contacts[-1][-1], (15936, 15899, 1))

    def test_frozen_panel(self):
        for rule in ("", "0", "1"):
            prog = Program((rule,))
            cal = calibrate(prog, 3)
            for w in words(2):
                r, contacts = replay(prog, w, cal, "python")
                self.assertEqual(len(r), len(contacts))
                self.assertTrue(all(s.k == k for k, s in enumerate(r)))
                self.assertEqual(r[-1].after is None, r[-1].choice == "empty")
                for s, probes in zip(r, contacts):
                    self.assertEqual(read(cal.taps[s.k], s.k, s.settled.q, s.raw),
                                     (s.low, s.last))
                    self.assertEqual(tuple(b for _, _, b in probes),
                                     (s.low, s.last) if s.low else (s.low,))

    def test_reduced(self):
        prog = Program(("1",))
        cal = calibrate(prog, 3)
        direct = replay(prog, "1", cal, "python")
        self.assertEqual(direct, replay(prog, "1", cal, "python", 20000))
        self.assertEqual(direct[1][-1][0], (32320, 32290, 0))
        self.assertEqual([r.choice for r in direct[0]], ["1"]*3)

    def test_limits(self):
        prog = Program(("0",))
        for count in (0, -1):
            with self.assertRaises(ValueError):
                calibrate(prog, count)
        with self.assertRaises(ValueError):
            calibrate(prog, 3, 10)
        with self.assertRaises(ValueError):
            replay(prog, "11", calibrate(prog, 3), limit=10)
