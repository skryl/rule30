import unittest

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import (
    clock, detect, highs, program, stretch, tape,
)
from research.general.rule30.rule30 import words
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.signal.track_signal import encode


class DuoTests(unittest.TestCase):
    def test_rules(self):
        for payload in ("001", "1010100111"):
            p = program(payload)
            self.assertEqual(tuple(map(len, p.rules)),
                             (20, 20, 24, 24, 20, 16*len(payload)+20, 0, 0))
            self.assertEqual(tuple(body(r) % 7 for r in p.rules), (5, 5, 0, 0, 5, 0, 0, 0))
            self.assertEqual(Board(0, header(p)).P, 1 << (384*len(payload)+476))
        for w in words(6):
            if w:
                self.assertEqual(tape(w), "".join("0"*16+encode(b) for b in w))
                self.assertEqual(body(tape(w)) % 7, 0)

    def test_complete_tapes_and_silent_steps(self):
        for payload in words(3):
            if len(payload) != 3:
                continue
            before, after = latch(payload), program(payload)
            for w in words(4):
                if not w:
                    continue
                run = iter(after.states(tape(w), 400))
                for i, (phase, queue) in enumerate(before.states(encode(w), 99)):
                    count = 16 if queue[0] == "1" and phase % 4 < 2 else 0
                    tail = 8 if queue[0] == "1" and phase % 4 >= 2 else 0
                    bits = [next(run) for _ in range(count+1+tail)]
                    self.assertEqual(bits[0], (phase, stretch(queue, i)))
                    self.assertEqual(bits[count][0], phase)
                    self.assertEqual("".join(t[0] for _, t in bits),
                                     "0"*count+queue[0]+"0"*tail)

    def test_read_dates_by_independent_ledger(self):
        for payload, w in (("001", "00000000001"), ("000", "1"), ("1000011111", "101")):
            p, raw = program(payload), tape(w)
            scale = Board(0, header(p)).P
            literal_scale = Board(0, initial(p, raw).data[1:-1]).P
            age = literal_scale*(body(raw)+1)+1
            raw_clock = clock(payload, w, 460)
            literal_clock = clock(payload, w, 460, literal=True)
            elapsed = 0
            for (phase, q), a, b in zip(p.states(raw, 460), raw_clock, literal_clock):
                self.assertEqual(a.launch, elapsed)
                self.assertEqual(a.head, q[0])
                self.assertEqual(b.head, q[0])
                self.assertEqual(a.read, elapsed+3*scale)
                self.assertEqual(b.read, age+(a.read << (len(raw)+1)))
                self.assertEqual(a.read % 7, (5+4*body(q)) % 7)
                self.assertEqual(b.read % 7, (5+body(q)) % 7)
                if q[0] == "1":
                    elapsed += scale*(1+(body(p.rules[phase]) << (3*len(q))))
                else:
                    elapsed += 3*scale
                scale *= 8

    def test_pair(self):
        for lit in (True, False):
            cycle = (4, 2, 4, 0) if lit else (1, 0, 1, 6)
            expected = [(88*m+i, r) for m in range(4)
                        for i, r in zip((16, 26, 60, 74), cycle)]
            ticks = clock("001", "0", 351, literal=lit)
            self.assertEqual([(i, p.read % 7) for i, p in enumerate(ticks)
                              if p.head == "1"], expected)
            yes = list(highs("001", "0"*11, 1600, literal=lit))
            no = list(highs("001", "0"*10+"1", 1600, literal=lit))
            for delay in range(7):
                shifted = [d+delay for d in yes]
                self.assertEqual(list(detect(shifted, literal=lit)),
                                 [28, 37, *range(47, 72, 4)])
                self.assertEqual(list(detect(shifted, literal=lit, delay=delay)),
                                 list(range(47, 72, 4)))
                self.assertEqual(list(detect(shifted[48:], literal=lit)),
                                 list(range(3, 24, 4)))
                self.assertFalse(list(detect((d+delay for d in no), literal=lit)))
            # Deleting the intervening high would forge the calibrated pair.
            self.assertEqual(list(detect([no[0], no[2]], literal=lit, delay=0)), [1])

    def test_marker_is_essential(self):
        # This live word violates Last. Both tests fire once before it
        # joins the same 312-command cycle as the live example.
        w = "0010001000100000001000100"
        dates = list(highs("001", w, 1600))
        self.assertEqual(list(detect(dates)), [63])
        self.assertEqual(list(detect(dates, delay=0)), [63])
        run = list(program("001").states(tape(w), 3936))
        live = list(program("001").states(tape("0"*10+"1"), 1200))
        self.assertIn(run[3624], live)
        self.assertEqual(run[3624], run[3936])

    def test_bad_inputs(self):
        for dates in ((-1,), (1, 1), (2, 1)):
            with self.assertRaises(ValueError):
                list(detect(dates))
        for p, w, n in (("001", "", 8), ("1", "0", 8), ("001", "0", -1)):
            with self.assertRaises(ValueError):
                list(highs(p, w, n))
        with self.assertRaises(ValueError):
            list(highs("001", "0", delay=-1))
        with self.assertRaises(ValueError):
            list(detect((), delay=-1))


if __name__ == "__main__":
    unittest.main()
