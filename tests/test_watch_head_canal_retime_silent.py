import unittest
from itertools import product

from research.watch_head_canal.retime_silent.watch_head_canal_retime_silent import PAIRS, PRESERVING, replay


class CanalSilentTests(unittest.TestCase):
    def test_idle_copies(self):
        for p in ("00", "10"):
            for right in ("0", "1", "110010"):
                run = replay(p, gates=["mirror"]*12, right=right)
                self.assertEqual(len(run.controls), 36)
                self.assertEqual(run.flips, ())
                self.assertEqual(run.packets, ())
                self.assertIsNone(run.alarm)

    def test_mirror(self):
        for p, final, count in (("01", 1, 3), ("11", 0, 2)):
            run = replay(p, gates=["mirror"])
            self.assertEqual(run.controls, ((168, 487), (194, 476), (201, 468)))
            self.assertEqual(len(run.flips), count)
            self.assertEqual(run.bits[-1], final)
            self.assertEqual(run.alarm, 1698+13*final)

    def test_clear(self):
        for p in ("01", "11"):
            run = replay(p, gates=["clear"])
            self.assertEqual(run.controls, ((168, 487), (187, 485), (201, 468)))
            self.assertEqual(run.flips, run.controls)
            self.assertEqual(run.bits[-1], 0)
            self.assertEqual(run.alarm, 1698)

    def test_common_schedule(self):
        for gates in product(PRESERVING, repeat=2):
            runs = [replay(p, gates=gates, right="1101") for p in PAIRS]
            self.assertTrue(all(r.controls == runs[0].controls for r in runs))
            self.assertEqual([r.alarm is not None for r in runs], [False, False, True, True])

    def test_long_line(self):
        gates = ["mirror"]*51
        for p in PAIRS:
            run = replay(p, gates=gates, n=3, right="110010")
            self.assertEqual(len(run.controls), 153)
            if p[1] == "0":
                self.assertEqual(run.flips, ())
            else:
                self.assertEqual(run.bits[-1], 1-int(p[0]))
                self.assertEqual(len(run.packets), 52)

    def test_python(self):
        for p in PAIRS:
            args = dict(gates=["mirror", "late", "clear"]*4)
            a = replay(p, **args)
            b = replay(p, backend="python", **args)
            self.assertEqual(a.controls, b.controls)
            self.assertEqual(a.flips, b.flips)
            self.assertEqual(a.packets, b.packets)
            self.assertEqual(a.alarm, b.alarm)

    def test_reject_mixed(self):
        for gate in ("early", "invert"):
            with self.assertRaises(ValueError):
                replay("01", gates=[gate])


if __name__ == "__main__":
    unittest.main()
