import unittest

from research.double_relay_bobbin_track.quiet_anchor_station.double_relay_bobbin_track_quiet_anchor_station import prepare, replay
from research.double_relay_bobbin_track.quiet_anchor.double_relay_bobbin_track_quiet_anchor import SMALL
from research.general.orbits.orbits import EXE


class AnchorStationTest(unittest.TestCase):
    def test_initial_split(self):
        bare, live = (replay(prepare(w, 0)) for w in ("", "0"))
        self.assertEqual(bare.report, (1, 4787, 1))
        self.assertEqual(bare.capture, (5, 4791, 0))
        self.assertEqual((bare.first, bare.forced), (11997, None))
        self.assertEqual(live.capture, (5, 4791, 1))
        self.assertEqual((live.first, live.forced), (None, 11997))

    def test_schedules(self):
        a, b = (prepare(w, 1) for w in ("0", "1"))
        self.assertEqual([q.k for q in (a, b)], [8, 8])
        self.assertEqual([q.contact for q in (a, b)], [(4603, 41583), (4601, 41559)])
        self.assertEqual(len(a.history), 9)
        self.assertEqual(len(b.history), 9)
        self.assertEqual(prepare("1", 1, rules=SMALL).k, 12)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the 108,575-tick aperture")
    def test_exhaustion(self):
        result = replay(prepare("0", 1))
        self.assertEqual(result.commands, 8)
        self.assertEqual(result.report, (3579, 40559, 1))
        self.assertEqual(result.capture, (4603, 41583, 0))
        self.assertEqual((result.first, result.forced), (108575, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prepare("", -1)
        with self.assertRaises(ValueError):
            prepare("", 0, loss=lambda j: -1)


if __name__ == "__main__":
    unittest.main()
