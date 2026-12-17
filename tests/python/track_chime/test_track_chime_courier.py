import os
import unittest

from research.tag_relay_apex.beat.tag_relay_apex_beat import baseline
from research.track_chime.courier.track_chime_courier import DELAY, Q, SLOW, period, replay, turn


class CourierTests(unittest.TestCase):
    def test_time(self):
        self.assertEqual(period(SLOW), Q)
        self.assertEqual(Q, 35*2**21)
        self.assertGreaterEqual(DELAY, Q*(Q+6)+482)
        self.assertEqual((DELAY+116-36181) % 68144, 0)
        dates = (116, 116+Q, 117+Q, 116+2*Q)
        self.assertEqual([baseline(t % 17036) for t in dates], [0, 1, 0, 0])

    def test_padding(self):
        for i, output in ((10, 2), (4, 15)):
            for k in (2, 9, 131):
                i = turn(k, i)
            self.assertEqual(i, output)
            for _ in range(SLOW):
                for _ in range(10):
                    i = turn(24, i)
                self.assertEqual(i, output)

    @unittest.skipUnless(os.getenv("TRACK_CHIME_COURIER_FULL"), "large exact cones")
    def test_relay(self):
        for hops, pads in ((2, 0), (1, 1)):
            for b in (0, 1):
                _, t, hits = replay(b, hops, pads, east="10001")
                self.assertEqual(t, period(pads)*hops+482)
                self.assertEqual(hits, (0, 1) if b else ())


if __name__ == "__main__":
    unittest.main()
