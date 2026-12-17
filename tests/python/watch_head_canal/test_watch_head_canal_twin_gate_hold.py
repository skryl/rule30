import unittest

from research.watch_head_canal.twin_gate_hold.watch_head_canal_twin_gate_hold import PAIRS, controls, replay


class TwinGateHoldTests(unittest.TestCase):
    def test_schedule(self):
        self.assertEqual(controls(0), ())
        self.assertEqual(controls(2), ((0, 6), (6, 10), (6, 11),
                                       (13, 6), (19, 10), (19, 11)))
        with self.assertRaises(ValueError):
            controls(-1)

    def test_before_and_after(self):
        for n in (0, 1):
            for uv in ("00", "10", "11"):
                first = 263+129*n+int(uv == "10")
                for m in (0, first-1, first, first+1, first+73):
                    r = replay(uv, n=n, m=m, right="110110010")
                    self.assertEqual(r.loaded, tuple(range(first, max(first, m)+1)))
                    self.assertEqual(r.fire, 13*max(first, m)+13)
                    self.assertEqual(r.alarm, r.fire+8)
                    if m <= first:
                        self.assertEqual(r.flips, ())
                    else:
                        self.assertEqual(r.flips[0], (13*first, 6))

    def test_common_release(self):
        for n in (0, 2):
            m = 300+129*n
            a = replay("00", m=m, n=n)
            b = replay("10", m=m, n=n)
            self.assertEqual((len(a.loaded), len(b.loaded)), (38, 37))
            self.assertEqual(a.alarm, 3921+1677*n)
            self.assertEqual(a.alarm, b.alarm)

    def test_no_request(self):
        for m in (0, 263, 562):
            r = replay("01", m=m, right="110101")
            self.assertEqual((r.flips, r.loaded, r.fire, r.alarm), ((), (), None, None))

    def test_scalar(self):
        for uv in PAIRS:
            a = replay(uv, m=307)
            b = replay(uv, m=307, backend="python")
            self.assertEqual((a.flips, a.loaded, a.fire, a.alarm),
                             (b.flips, b.loaded, b.fire, b.alarm))


if __name__ == "__main__":
    unittest.main()
