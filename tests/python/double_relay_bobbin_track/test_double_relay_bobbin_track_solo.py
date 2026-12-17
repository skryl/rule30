from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import _trace
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import prior, rank, start
from research.double_relay_bobbin_track.solo.double_relay_bobbin_track_solo import DARK, End, PADDED, Solo, compare, terminated
from research.double_relay_bobbin_track.witness.double_relay_bobbin_track_witness import replay
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import Program


class SoloTests(TestCase):
    def test_self_arming_on_raw_variable_lengths(self):
        p = Program(("1",))
        with patch.object(Program, "states", side_effect=AssertionError):
            for w in ("1", "01", "001"):
                core, t = start(p, w)
                g = len(core)-1
                x = [a for a, _ in _trace(int(core[::-1], 2), t+g, t+40)]
                for s in (0, t//2, t):
                    offset = x.index(1, s)
                    self.assertEqual(offset, t)
                    r = Solo(p, terminated, g)
                    for i, tick in enumerate((15, 22, 33, 39)):
                        self.assertEqual(r.date(), tick)
                        self.assertEqual(prior(r.z), w[:i])
                        self.assertEqual(rank(r.z), i)
                        item = r.push(x[offset+tick])
                        self.assertEqual(item.answer, int((w+"111")[i]))
                        self.assertEqual(item.after_input, i >= len(w))

    def test_physical_disarming_and_permanent_quiet(self):
        trial = replay()
        original, edited = trial.columns
        self.assertEqual(trial.moving_bits, (0, 1))
        self.assertEqual(trial.moving_date, 32320)
        self.assertEqual(trial.date, 33)
        for x, answers in ((original, [1]*4), (edited, [1, 1, 0])):
            r = Solo(Program(("1",)), terminated, 3)
            for i, bit in enumerate(answers):
                self.assertEqual(trial.times[i], r.z*r.q.P)
                self.assertEqual(r.push(x[r.date()]).answer, bit)
            if x is edited:
                self.assertEqual(r.z, DARK)
                self.assertIsNone(r.date())
                for value in (0, 1):
                    self.assertIsNone(r.push(value))
                    self.assertEqual(r.z, DARK)
            else:
                self.assertEqual(r.z*r.q.P, trial.times[4])

    def test_two_types_of_frame(self):
        # Marker at index 0 means another ordinary two-cell frame.
        # At index 1 the current three-cell frame is the last.
        q = End(8, 32, lambda i: (i == 1, 15))
        for n in range(5):
            raw = encode("1"+"10"*n+"010")
            self.assertTrue(q(raw))
            self.assertFalse(any(q(raw[:j]) for j in range(len(raw))))
            self.assertFalse(q(raw+"0"))
        for n in (0, 1, 20, 50):
            for bits in product("01", repeat=2):
                self.assertTrue(PADDED(encode("0"*n+"1"+"".join(bits))))

    def test_eight_rule_calibrated_heads(self):
        self.assertEqual(compare("0100", 320), tuple(range(120, 321, 40)))
        self.assertEqual(compare("00100", 320), ())
        self.assertEqual(compare("000100", 320), (240, 280, 320))
        for i in (32, 79, 120, 161, 200, 300):
            self.assertEqual(compare("0100", 320, flip=i), tuple(range(120, i, 40)))

    def test_rejected_settings(self):
        with self.assertRaises(ValueError):
            End(0, 6, lambda i: (True, 0))
        with self.assertRaises(ValueError):
            Solo(Program(("1",)), terminated, -1)
        with self.assertRaises(ValueError):
            compare("00", 80)
        with self.assertRaises(ValueError):
            Solo(Program(("1",)), terminated).push("01")
