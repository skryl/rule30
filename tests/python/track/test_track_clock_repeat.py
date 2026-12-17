import unittest

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program
from research.track.clock.track_clock import detect, schedule
from research.track.clock_repeat.track_clock_repeat import latch, listen, pulses
from research.track.signal.track_signal import encode


class Recurring(unittest.TestCase):
    def test_settled(self):
        series = list(pulses("010", "00000", 510))
        self.assertEqual([i for i in range(40) if series[200+i].head == "1"],
                         [0, 10, 20, 34])
        for dates in [[p.read for p in series], [p.launch for p in series]]:
            self.assertEqual(list(detect(dates)), [210]+list(range(220, 510, 40)))
            for start in range(200, 450):
                self.assertEqual(listen(dates, start),
                                 [start+21+(-start) % 40])
            self.assertFalse(list(detect(dates[201:261])))
            self.assertEqual(listen(dates, 201), [261])

    def test_live(self):
        # Independent X / middle replay. The complete queue AND phase recur.
        program = latch("010")
        self.assertEqual(program.rules[4], "000000100000")
        self.assertEqual(program.rules[5], encode("010", 2)+"000000100000")
        tape = start = encode("00100")
        period = Board(0, header(program)).P
        times = []
        for k, p in enumerate(pulses("010", "00100", 4*184)):
            if k % 184 == 0:
                self.assertEqual((k % 8, tape), (0, start))
            self.assertEqual(p.head, tape[0])
            rank = ((body(tape)+4) << (3*k))-(body(start)+1)
            self.assertEqual(p.read, period*rank)
            times.append(p.read)
            tape = tape[1:]+(program.rules[k % 8] if tape[0] == "1" else "")
        self.assertFalse(list(detect(times)))
        self.assertFalse(any(listen(times, k) for k in range(0, 650, 5)))

    def test_guards(self):
        with self.assertRaises(ValueError):
            list(pulses("010", ""))
        with self.assertRaises(ValueError):
            listen(range(60), 0)
        with self.assertRaises(ValueError):
            listen(range(70), -1)
        with self.assertRaises(ValueError):
            list(schedule(Program(("01",)), "0"))
