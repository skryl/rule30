from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import clock
from research.double_relay_bobbin_track.latch_duo_shutter.double_relay_bobbin_track_latch_duo_shutter import accepted, location, prepare, replay


class ShutterTests(TestCase):
    def test_gate(self):
        for seed, u, b in ((237, 0, 0), (236, 0, 1), (585, 1, 0), (584, 1, 1)):
            for edit in (None, "permit", "payload"):
                trial = replay(seed, flip=edit)
                y = (u ^ (edit == "permit")) & (b ^ (edit == "payload"))
                self.assertEqual((trial.permit, trial.payload), (u, b))
                self.assertEqual(trial.contact, f"{1-u}0{b}00000")
                self.assertEqual(trial.rails, "01" if y else "10")
                self.assertEqual(trial.missed, 15648 if y else None)
                self.assertEqual(trial.missed, trial.double_zero)

    def test_direct_python(self):
        self.assertEqual(replay(584, compact=True, backend="python").missed, 1062)
        self.assertIsNone(replay(236, compact=True, backend="python").missed)

    def test_calendar(self):
        for t in (0, 1, 278, 1 << 530):
            a = location(t)
            self.assertGreaterEqual(a, 32*t+153)
            self.assertEqual((38+a+39*t) % 143, 114)
            self.assertEqual(t+2*a-3, 3641*t+4725)
            self.assertEqual((t+2*a-3) % 35, t % 35)

    def test_source(self):
        w = "0"*11
        self.assertEqual(accepted("001", w, 1600)[:6], [620, 812, 1028, 1116, 1204, 1292])
        self.assertEqual(accepted("001", "0"*10+"1", 1600), [])
        for p in ("001", "010", "111"):
            pulses = list(clock(p, w, 1600, literal=True))
            high = [k for k, pulse in enumerate(pulses) if pulse.head == "1"]
            self.assertTrue(all(j-i >= 9 for i, j in zip(high, high[1:])))
            self.assertEqual(accepted(p, w, 1600), [i for i, j in zip(high, high[1:])
                                                   if (pulses[j].read-pulses[i].read) % 7 == 3])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prepare(584, 3, location(3), (3, 1))
        with self.assertRaises(ValueError):
            prepare(584, 3, location(3)+1, (1, 3))
        with self.assertRaises(ValueError):
            replay(584, flip="elsewhere")
        with self.assertRaises(ValueError):
            replay(3, compact=True)
