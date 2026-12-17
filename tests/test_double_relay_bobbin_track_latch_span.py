import unittest

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch_span.double_relay_bobbin_track_latch_span import clock, detect, highs, program, tape
from research.general.rule30.rule30 import words
from research.track.clock.track_clock import schedule
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.signal.track_signal import encode


class SpanTests(unittest.TestCase):
    def test_encodings(self):
        for payload in ("010", "1111111111"):
            old, new = latch(payload), program(payload)
            self.assertEqual(len(new.rules), 8)
            for i in range(8):
                self.assertEqual(new.rules[i], old.rules[i]+("0"*16 if i in (2, 3) else ""))
            self.assertEqual(tuple(body(r) % 7 for r in new.rules), (1, 1, 0, 0, 1, 5, 0, 0))
            self.assertEqual(len(header(new)), len(header(old)))
            self.assertEqual(Board(0, header(new)).P, 1 << (192*len(payload)+284))
        for word in words(6):
            if word:
                self.assertEqual(len(tape(word)), 24*len(word))
                self.assertEqual(body(tape(word)) % 7, 0)

    def test_every_rank(self):
        for payload in words(3):
            if len(payload) != 3:
                continue
            old, new = latch(payload), program(payload)
            for word in words(5):
                if not word:
                    continue
                expanded = iter(new.states(tape(word), 300))
                for i, (phase, queue) in enumerate(old.states(encode(word), 80)):
                    expected = "".join(b+("0"*16 if b == "1" and (i+j) % 4 < 2 else "")
                                       for j, b in enumerate(queue))
                    self.assertEqual(next(expanded), (phase, expected))
                    if phase % 4 < 2 and queue[0] == "1":
                        for _ in range(16):
                            self.assertEqual(next(expanded)[1][0], "0")

    def test_clock(self):
        for payload, word in (("010", "00000"), ("010", "00100"), ("0101010011", "110")):
            p, raw = program(payload), tape(word)
            period = Board(0, header(p)).P
            scale = Board(0, initial(p, raw).data[1:-1]).P
            age = scale*(body(raw)+1)+1
            states = p.states(raw, 640)
            ticks = zip(states, clock(payload, word, 640), clock(payload, word, 640, literal=True))
            for i, ((_, queue), a, b) in enumerate(ticks):
                self.assertEqual(a.head, queue[0])
                self.assertEqual(b.head, queue[0])
                self.assertEqual(a.read % 7, (5+4*body(queue)) % 7)
                self.assertEqual(b.read % 7, (5+body(queue)) % 7)
                self.assertEqual(b.read, age+(a.read << (len(raw)+1)))
                self.assertEqual(b.read, 1+scale*((body(queue)+4) << (3*i)))
                self.assertEqual(a.read, a.launch+(3*period << (3*i)))

    def test_legal_coincidences(self):
        # Recover two original ten-command gaps from an equal-residue triple.
        # On unpadded clocks, BellFour has two possible local certificates.
        for payload in ("000", "010", "101", "111"):
            for word in words(5):
                if not word:
                    continue
                old = [(i, p.read) for i, p in enumerate(schedule(latch(payload), word, 260))
                       if p.head == "1"]
                dates = list(highs(payload, word, 260))
                for j in detect(dates, residue=None):
                    self.assertEqual(old[j][0]-old[j-1][0], 10)
                    self.assertEqual(old[j-1][0]-old[j-2][0], 10)
                gaps = [((j-i), (b-a) % 7) for (i, a), (j, b) in zip(old, old[1:])]
                for u, v, w in zip(gaps, gaps[1:], gaps[2:]):
                    if (u[1], v[1], w[1]) == (3, 3, 4):
                        self.assertTrue((u[0], v[0]) == (10, 14) or (v[0], w[0]) == (10, 10))

    def test_late(self):
        for literal in (False, True):
            delay = 2**24-1 if literal else 7*2**22
            yes = list(highs("010", "00000", 600, literal=literal, delay=delay))
            no = list(highs("010", "00100", 600, literal=literal, delay=delay))
            self.assertEqual(list(detect(yes)), [21, 22, 26, 30])
            self.assertEqual(list(detect(no, residue=None)), [])
            # Two consecutive phase-five highs also occur on the live input.
            self.assertEqual([x % 7 for x in no[9:11]], [5, 5])
            for i in range(7):
                self.assertEqual(list(detect((x+i for x in yes[23:]), residue=None)), [3, 7])
            seed = [(i, p.read % 7) for i, p in enumerate(clock("010", "0", 287, literal=literal))
                    if p.head == "1"]
            x = 3 if literal else 4
            self.assertEqual(seed, [(72*j+k, v) for j in range(4)
                                    for k, v in ((0, 5), (26, 5), (36, 5), (66, x))])

    def test_bad_inputs(self):
        for dates in ((-1,), (1, 1), (3, 2)):
            with self.assertRaises(ValueError):
                list(detect(dates))
        for p, w, n in (("010", "", 8), ("1", "0", 8), ("010", "0", -1)):
            with self.assertRaises(ValueError):
                list(highs(p, w, n))
        with self.assertRaises(ValueError):
            list(highs("010", "0", delay=-1))


if __name__ == "__main__":
    unittest.main()
