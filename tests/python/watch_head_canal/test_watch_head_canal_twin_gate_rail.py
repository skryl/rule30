import unittest

from research.watch_head_canal.twin_gate_rail.watch_head_canal_twin_gate_rail import PAIRS, WIDE, install, replay, wire


class TwinGateRailTests(unittest.TestCase):
    def test_short_command(self):
        self.assertEqual(len(install("00").data), 937)
        s = wire()
        self.assertEqual(len(s), 130)
        self.assertEqual("".join(str(s[t][1] >> 19 & 1) for t in (37, 50, 63)), "010")
        fixed, low, upper = s[-1]
        self.assertEqual({(low | i << fixed) % (1 << 72) for i in upper}, {WIDE})

    def test_ordinary(self):
        for n in (0, 1, 3):
            for uv, value, alarm in (("00", "10", 3440), ("11", "10", 3440),
                                     ("01", "00", None), ("10", "01", 3453)):
                r = replay(uv, n=n, right="00110111")
                self.assertEqual(r.samples, value)
                self.assertEqual(r.flips, ())
                self.assertEqual(r.alarm, alarm+1677*n if alarm else None)

    def test_toggle(self):
        for n in (0, 2):
            for uv in PAIRS:
                for a in (0, 1):
                    r = replay(uv, n=n, flip=a)
                    self.assertEqual(r.flips, ((2063+1677*n+13*a, 430),))
                    expected = 3440+1677*n+13*a if uv == "01" else None
                    self.assertEqual(r.alarm, expected)

    def test_arbitrary_lap(self):
        for k in (2, 9, 101, 773):
            r = replay("01", flip=k, right="111001101")
            self.assertEqual(r.alarm, 3440+13*k)
            self.assertEqual(r.alarm-r.flips[0][0], 1377)
        with self.assertRaises(ValueError):
            replay("00", flip=11)

    def test_scalar(self):
        for uv, flip in (("10", None), ("01", 11), ("11", 0)):
            a = replay(uv, flip=flip)
            b = replay(uv, flip=flip, backend="python")
            self.assertEqual((a.samples, a.flips, a.fire, a.alarm),
                             (b.samples, b.flips, b.fire, b.alarm))


if __name__ == "__main__":
    unittest.main()
