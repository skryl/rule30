import unittest

from research.compass_queue.flare_beacon import compass_queue_flare_beacon as beacon
from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.quad.branch.quad_branch import PRELOAD
from research.general.rule30.rule30 import Row


class Beacon(unittest.TestCase):
    def test_duration(self):
        for k in range(40):
            a, b = (beacon.launches(k, e) for e in (0, 1))
            self.assertEqual(a[1:3], ((770, "01"), (818, "1")))
            self.assertEqual(b[1:3], ((770, "11"), (6930, "11")))
            self.assertEqual(b[-1], (beacon.ticks(k), "1"+"0"*k))
            self.assertLess(a[-1][0], b[-1][0])
            self.assertEqual(a[-1][1], "0"*k)
        self.assertEqual((beacon.ticks(0), beacon.ticks(1)), (7058, 39826))

    def test_initial_rays(self):
        self.assertEqual(len(tuple(beacon.rays())), 4096)
        for b in (0, 1):
            z = beacon.HIGH ^ (b << 11)
            self.assertEqual(beacon.evolve(z, 2048), z ^ 1)
            self.assertEqual(beacon.evolve(z, 32) >> 11, (z >> 11) ^ 1)
            self.assertEqual(beacon.evolve(z, 1) >> 23, 3)
            self.assertEqual(z >> 11 & 1, b)

    def test_detector_cones(self):
        t = beacon.ticks(0)
        for b in (0, 1):
            z = beacon.HIGH ^ (b << 11)
            x = Row(f"{z:025b}"[::-1], 6-t)
            # Only this 25-bit ray and its blank extension intersect the cones.
            windows = [(i, 6, 8) for i in range(t+1)]
            _, data = sample(x, windows)
            self.assertNotIn(beacon.MARK, data[:-1])
            self.assertEqual(data[-1], str(b)+"0100001")
            edit = (6930, 6-t+6930)
            _, diag = sample(x, windows, flip=edit)
            self.assertEqual(data[:-1], diag[:-1])
            self.assertEqual(diag[-1], str(1-b)+"0100001")

    def test_free_suffix(self):
        for n in (1, 3, 7):
            pin = 6+13*n
            arrival = 15+26*n
            west = "".join(bit(18+i-pin) for i in range(-512, pin))
            for tail in ("", "1", "00101011", "1"*33):
                for b in (0, 1):
                    x = Row(west+str(b)+"010000"+tail, -512)
                    _, data = sample(x, [(s, -2, 4) for s in range(arrival+100)])
                    self.assertNotIn("0011", data[:arrival])
                    if b:
                        self.assertEqual(data[arrival], "0011")
                    else:
                        self.assertNotIn("0011", data)

    @unittest.skipUnless(PRELOAD.is_file(), "full inverse strip needs preload_fast")
    def test_full_pair(self):
        a, b = (beacon.encode(0, x) for x in (0, 1))
        self.assertEqual(a.start, b.start)
        changed = [a.start+i for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v]
        self.assertEqual(changed, [6-7058+11])
        self.assertIsNone(beacon.replay(0, 0).first)
        self.assertEqual(beacon.replay(0, 1).first, 7058)
        self.assertEqual(beacon.early_edit(0), (6930, -122, "00100001"))
        _, later = sample(b, [(7058+t, 6, 8) for t in range(65)], flip=(7058, 6))
        self.assertEqual(later.index(beacon.MARK, 1), 53)

    def test_relay_boundary(self):
        for b in (0, 1):
            y = (beacon.HIGH ^ (b << 11)) << 2
            t = beacon.ticks(0)
            # The two wall bits immediately below the ray at T are both one.
            forced = [r for r in range(4) if beacon.evolve(y+r, t) % 4 == 3]
            self.assertEqual(forced, [3-b])

    def test_bad_parameters(self):
        with self.assertRaises(ValueError):
            beacon.ticks(-1)
        with self.assertRaises(ValueError):
            beacon.encode(0, 2)
        with self.assertRaises(ValueError):
            beacon.west(0, 1, -1)
