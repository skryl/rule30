import os
import unittest

from research.tag_relay_apex.beat.tag_relay_apex_beat import baseline
from research.track_chime.courier.track_chime_courier import DELAY as PREVIOUS, Q, period
from research.track_chime.courier_join.track_chime_courier_join import DELAY, EPOCH, SITE, SLOT, START, gate, parameters, replay


class JoinTests(unittest.TestCase):
    def test_clock(self):
        self.assertEqual(Q, 70*SLOT)
        self.assertEqual(EPOCH, SLOT-gate.ARRIVAL)
        self.assertEqual(parameters(67), (26, 0, 2))
        self.assertEqual(parameters(68), (13, 2, 1))
        self.assertEqual(DELAY, 5387607418616635)
        self.assertGreaterEqual(DELAY, PREVIOUS+EPOCH-482+5)
        self.assertEqual(DELAY % SLOT, START)
        self.assertEqual(SITE, -884)
        self.assertEqual([baseline(i) for i in (5, 6)], [1, 1])

    def test_overlap(self):
        face, _ = gate.controls()
        self.assertEqual(face[-5], "0")
        self.assertEqual(face[-6], "1")

    @unittest.skipUnless(os.getenv("TRACK_CHIME_JOIN_FULL"), "million-tick raw replay")
    def test_launch(self):
        epoch = period(0)+EPOCH
        self.assertEqual(replay(0)[1:], (epoch, 4, 13))
        self.assertEqual(replay(1)[1:], (epoch, 12, 12))


if __name__ == "__main__":
    unittest.main()
