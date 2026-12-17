import unittest

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay, signals
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import words


class ThreeHighs(unittest.TestCase):
    def test_stream(self):
        self.assertEqual(tuple(signals("1" * 21)), (20,))
        self.assertEqual(tuple(signals("10" * 11)), (20,))
        self.assertEqual(tuple(signals("1" + "0" * 19 + "1")), ())
        with self.assertRaises(ValueError):
            tuple(signals("10x"))
        with self.assertRaises(ValueError):
            replay("", "010")

    def test_anchor(self):
        short = replay("00100", "00000")
        loop = replay("00100", "00100")
        self.assertEqual((short.fired, short.empty), ((170, 180, 190), 200))
        self.assertEqual(short.highs[-3:], (170, 180, 190))
        self.assertEqual((loop.fired, loop.empty), ((), None))
        self.assertIn(32, loop.highs)
        self.assertIn(42, loop.highs)

    def test_raw_commands(self):
        for payload in words(3):
            if not payload:
                continue
            program = track(payload).program
            for w in words(4):
                r = replay(payload, w, 400)
                expected = tuple(program.states(encode(w), 400))
                highs = {t for t, (_, tape) in enumerate(expected[:400]) if tape.startswith("1")}
                self.assertEqual(set(r.highs), highs)
                self.assertEqual(r.fired, tuple(t for t in sorted(highs)
                                               if t - 10 in highs and t - 20 in highs))
                self.assertEqual(r.empty, None if expected[-1][1] else len(expected) - 1)
                if r.fired:
                    self.assertIsNotNone(replay(payload, w, r.fired[0] + 200).empty)

    def test_early_and_repeated(self):
        self.assertEqual(replay("00100", "00000", 171).fired, (170,))
        self.assertIsNone(replay("00100", "00000", 171).empty)
        self.assertEqual(replay("00100", "1").fired, (21,))
        self.assertEqual(replay("00100", "1").empty, 72)
