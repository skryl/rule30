from unittest import TestCase
from unittest.mock import patch

from research.double_relay_bobbin_track.solo.double_relay_bobbin_track_solo import DARK
from research.double_relay_bobbin_track.solo_moor.double_relay_bobbin_track_solo_moor import first_bit, fixture, two
from research.general.rule30.rule30 import Program


class MoorTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trials = fixture("11"), fixture("01")

    def test_same_west(self):
        a, b = self.trials
        self.assertEqual(a.western, -1_049_351)
        self.assertEqual(a.western, b.western)
        self.assertNotEqual(a.tape, b.tape)
        self.assertEqual((a.tape ^ b.tape) & 511, 0)
        self.assertEqual((a.plain.index(1), b.plain.index(1)), (1_021_184, 1_022_208))

    def test_one_timing_bit(self):
        for b, trial in zip((1, 0), self.trials):
            self.assertEqual(trial.east.index(1), trial.arrival)
            self.assertEqual(trial.plain[-1], b)
            self.assertEqual(trial.edited[-1], 1-b)
            for start in (trial.release, trial.arrival):
                for column in (trial.plain, trial.edited):
                    got = first_bit(column[start:], trial.east[start:])
                    self.assertEqual(got, trial.arrival-start if column[-1] else None)

    def test_emitted_contrast(self):
        with patch.object(Program, "states", side_effect=AssertionError):
            for b, t in zip((1, 0), self.trials):
                self.assertEqual(t.emission, 870656 if b else 117504)
                self.assertEqual(t.moving_bit, b)
                self.assertEqual(t.edit_site, -150561 if b else -904737)
                self.assertEqual(t.emission-t.edit_site, t.arrival)
                self.assertEqual(t.plain[:-1], t.edited[:-1])
                records, z = two(t.plain[t.release-9:])
                self.assertEqual([s.data.answer for s in records], [b, 1, 1-b])
                self.assertEqual([s.timing_bit for s in records], [1, 0, 0])
                self.assertNotEqual(z, DARK)
                records, z = two(t.edited[t.release-9:])
                self.assertEqual([s.data.answer for s in records], [b, 1, b])
                self.assertEqual(z, DARK)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            fixture("1")
        with self.assertRaises(ValueError):
            fixture("01", "1")
