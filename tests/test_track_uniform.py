import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import words
from research.track_chime.overview.track_chime import delay
from research.track.clock_repeat.track_clock_repeat import latch, pulses
from research.track.origin.track_origin import initial, prefixes
from research.track.signal.track_signal import encode
from research.track.uniform.track_uniform import BLOCK, TURN, alarms, pack, visits


class UniformTests(unittest.TestCase):
    def test_padding(self):
        for m in range(86):
            v = pack("01" * (m//2) + "0" * (m % 2))
            self.assertEqual((len(v)+1) % 12, 0)
            self.assertTrue(m < len(v) <= m+12)
            self.assertEqual(len(v.lstrip("0"))-1, m)

    def test_initial_rows(self):
        program = latch("010")
        seen = set()
        for w in words(3):
            ticks = (0, 1, 2, 17, 100, 2048)
            _, rows = prefixes(program, pack(w), ticks, "auto")
            self.assertEqual(rows[0], initial(program, pack(w)).data)
            self.assertTrue(rows[0].startswith("10"))
            for row in rows:
                self.assertNotIn(row, seen)
                seen.add(row)
        for w in ("00100", "00000", "10001000011"):
            ticks = (7, 11, 19, 32, 109)
            self.assertEqual(prefixes(program, pack(w), ticks)[1],
                             prefixes(program, pack(w), ticks, "python")[1])

    def test_independent_dates(self):
        # Rebuild the queue, bypassing the incremental elapsed-time formula.
        for payload in ("0", "010", "11011"):
            p = latch(payload)
            for w in ("0", "10", "00000", "00100", "10101101001", "01"*12):
                v = pack(w)
                step = 1 << (len(initial(p, v).data)+2)
                q = encode(w)
                prior = 0
                for c in visits(payload, w, 350):
                    self.assertEqual(c.head, q[0])
                    self.assertEqual(c.tick, 1 + (body(q)+144)*step)
                    self.assertGreater(c.west, prior)
                    self.assertEqual(c.tick % BLOCK, 1)
                    q = q[1:] + (p.rules[c.command % 8] if q[0] == "1" else "")
                    step *= 8
                    prior = c.east

    def test_delivery(self):
        for w in ("00000", "00100", "0", "01"*7):
            for lag in (0, 3, 1000000):
                prev = 0
                for e, c in zip(pulses("010", w, 316), visits("010", w, 316), strict=True):
                    begin = c.arrival(c.west, lag)
                    end = c.arrival(c.east, lag)
                    self.assertGreater(begin, prev+TURN)
                    self.assertEqual(begin % BLOCK, 0)
                    self.assertEqual(end % 35, (e.read+delay(w)) % 35)
                    self.assertEqual(begin % 35, end % 35)
                    prev = end
                hits = alarms(visits("010", w), lag)
                if w == "00000":
                    self.assertEqual(hits, [220, 260, 300])
                if w == "00100":
                    self.assertEqual(hits, [])

    def test_errors(self):
        with self.assertRaises(ValueError):
            next(visits("010", ""))
        c = next(visits("010", "0"))
        for x, lag in ((c.west-1, 0), (c.east+1, 0), (c.west, -1)):
            with self.assertRaises(ValueError):
                c.arrival(x, lag)
