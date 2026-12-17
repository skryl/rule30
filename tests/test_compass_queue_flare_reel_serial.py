import unittest

from research.compass_queue.flare_reel.compass_queue_flare_reel import due, replay as ordinary
from research.compass_queue.flare_reel_serial.compass_queue_flare_reel_serial import controls, point, replay
from research.general.rule30.rule30 import words


class ReelSerialTests(unittest.TestCase):
    def test_every_schedule(self):
        for v in words(4):
            if not v:
                continue
            with self.subTest(v=v):
                n = len(v)
                run = replay(v)
                self.assertEqual(run.first, None if "1" in v else due(n))
                self.assertEqual(run.contacts[4*n].tape, "01"*v.count("1"))
                if n <= 3:
                    ref = replay(v, backend="python")
                    self.assertEqual(run.contacts, ref.contacts)
                    self.assertEqual(run.clock, ref.clock)

    def test_same_history(self):
        n = 4
        base = ordinary("0"*n)
        for i in range(n):
            r = replay("0"*i+"1"+"0"*(n-i-1))
            j = 2*(n+i)
            t, x = point(n, i)
            self.assertEqual(r.contacts[:j], base.contacts[:j])
            self.assertEqual(r.contacts[j].tape, "01"+base.contacts[j].tape[2:])
            self.assertEqual((r.contacts[j+1].tick, r.contacts[j+1].site), (t+22, x+22))
            self.assertIsNone(r.first)

    def test_late_changes(self):
        v = "100111"
        self.assertEqual(len(controls(v)), 4)
        a = replay(v)
        b = replay("100000")
        self.assertEqual(a.clock, b.clock)
        self.assertEqual(a.contacts[:18], b.contacts[:18])
        self.assertEqual(a.contacts[24].tape, "01"*4)
        self.assertEqual(b.contacts[24].tape, "01")

    def test_bad_input(self):
        for v in ("", "100a"):
            with self.assertRaises(ValueError):
                replay(v)
