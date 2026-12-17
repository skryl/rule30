"""Check the selected Queue tap, both return modes and the site-one word."""

from unittest import TestCase, skipUnless

from research.compass_queue.lamp.compass_queue_lamp import GUARD, prepare, replay, selected
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import EXE
from research.quad.branch.quad_branch import PRELOAD
from research.general.rule30.rule30 import Program


class TestQueueLamp(TestCase):
    program = Program(("",))

    def test_all_extensions(self):
        # Exactly ten unknown bits are in the 13-cell light cone.
        for bit in (0, 1):
            modes = {evolve(GUARD + (bit << 34) + (tail << 35), 16) & 8191
                     for tail in range(1024)}
            self.assertEqual(modes, {3613, 7709} if bit else {4521})

    def test_empty(self):
        trial = selected(self.program, "", 0, 8)
        self.assertEqual((trial.strobe, trial.tap, trial.raw), (3, -15, 0))
        self.assertEqual((trial.cell, trial.capture, trial.landing), (5151, 96, 8672))
        self.assertEqual(replay(trial, "python")[1:], (4521, []))

    def test_zero(self):
        trial = selected(self.program, "0", 0)
        self.assertEqual((trial.cell, trial.capture, trial.landing), (8991, 96, 15072))
        self.assertEqual(replay(trial)[1:], (4521, []))
        self.assertEqual(replay(trial, flip=True)[1:], (3613, [15073, 15090, 15107]))

    def test_one(self):
        trial = selected(self.program, "1", 0)
        self.assertEqual((trial.cell, trial.capture, trial.landing), (10911, 96, 18272))
        self.assertEqual(replay(trial)[1:], (3613, [18273, 18290, 18307]))
        self.assertEqual(replay(trial, flip=True)[1:], (4521, []))

    @skipUnless(EXE.is_file() and PRELOAD.is_file(), "native runners required")
    def test_after_zero(self):
        for w in ("00", "01"):
            trial = selected(self.program, w, 1, 8)
            self.assertEqual((trial.strobe, trial.tap, trial.capture), (27, -25, 864))
            self.assertEqual(replay(trial)[2], [131041] if w == "01" else [])

    def test_bad_arguments(self):
        for k, u, extra in ((-1, 1, 42), (1, -1, 42), (1, 1, 7)):
            with self.assertRaises(ValueError):
                prepare(self.program, "1", k, u, extra)
        for w, leading in (("0", -1), ("", 1), ("1", 1), ("0x", 1)):
            with self.assertRaises(ValueError):
                selected(self.program, w, leading)
