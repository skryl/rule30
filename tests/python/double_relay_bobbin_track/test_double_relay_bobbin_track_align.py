import unittest

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.align.double_relay_bobbin_track_align import BLOCK, DELAY, pack, run, schedule, source
from research.general.rule30.rule30 import words
from research.track_chime.overview.track_chime import delay
from research.track.clock_repeat.track_clock_repeat import latch, pulses
from research.track.signal.track_signal import encode


class AlignmentTest(unittest.TestCase):
    def test_padding(self):
        seen = set()
        for u in words(5):
            v = pack(u)
            self.assertEqual(v.rstrip("0")[:-1], u)
            self.assertNotIn(v, seen)
            seen.add(v)
            self.assertEqual(pow(2, len(v)+1, 35), 1)
            self.assertEqual((len(v)+1) % 12, 0)
            self.assertLessEqual(len(v), len(u)+12)
            self.assertTrue(source("010", u).data.startswith("10"+pack(encode(u))))

    def test_physical_equation(self):
        for payload in ("0", "010", "10101"):
            p = latch(payload)
            for w in ("0", "01", "111", "00000", "00100", "010101"):
                tape = encode(w)
                scale = 1 << (len(source(payload, w).data)+2)
                for i, ((head, t), event) in enumerate(zip(schedule(payload, w, 280),
                                                            pulses(payload, w, 280), strict=True)):
                    self.assertEqual(head, tape[0])
                    self.assertEqual(t, 1+scale*(body(tape)+4))
                    self.assertEqual((t+DELAY) % BLOCK, 0)
                    self.assertEqual((t+DELAY) % 35, (event.read+delay(w)) % 35)
                    tape = tape[1:]+(p.rules[i % 8] if head == "1" else "")
                    scale *= 8

    def test_fixed_delivery(self):
        self.assertEqual(DELAY, 73400319)
        for w, answer in (("00000", 220), ("00100", None), ("0", 20), ("00", 60)):
            seq = list(run("010", w, 440))
            self.assertEqual(next((i for i, _, s in seq if s == 3), None), answer)
            changed = list(run("010", w, 440, lambda i: (i % 47)**3))
            self.assertEqual([(i, t % 35, s) for i, t, s in seq],
                             [(i, t % 35, s) for i, t, s in changed])

    def test_reject_bad_transport(self):
        with self.assertRaises(ValueError):
            list(run("010", "0", 30, lambda _: -1))
        with self.assertRaises(ValueError):
            list(run("010", "0", 30, lambda i: (1 << 2000) if i == 0 else 0))
