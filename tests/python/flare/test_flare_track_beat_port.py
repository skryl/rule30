import unittest
from itertools import product

from research.flare.track_beat_port.flare_track_beat_port import install, replay, stream, zero_branch


class TrackPort(unittest.TestCase):
    def test_online(self):
        for h in range(18):
            for path in product((h+2, h+3), repeat=4):
                bits = "".join("0"*(k+1)+"1" for k in (*path, h))
                ticks = list(stream(h, iter(bits)))
                self.assertEqual([4, 4, 4, 4, 10], [t % 11 for t in ticks])
                self.assertEqual(ticks, sorted(set(ticks)))
        with self.assertRaises(ValueError):
            list(stream(1, "0a"))
        with self.assertRaises(ValueError):
            list(stream(-1, "1"))

    def test_trial(self):
        self.assertEqual(zero_branch(), (125, 257, 362))
        for m in range(3):
            for backend in ("auto", "python"):
                q = replay(m, backend=backend)
                self.assertEqual(q.station, 94+143*m)
                self.assertEqual(q.packets, zero_branch())
                self.assertEqual(q.first_00_end, 545+286*m)
                self.assertEqual(q.spatial, 546+286*m)
        with self.assertRaises(ValueError):
            install(-1)
