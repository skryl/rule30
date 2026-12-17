from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target, encode_program
from research.compass_bell.duet.compass_bell_duet import EXAMPLE, extra, scale
from research.compass_bell.sync.compass_bell_sync import Visit, brake, build, check, delay, native, replay, tint
from research.general.rule30.rule30 import Program


class TestCompassBellSync(TestCase):
    def test_slots(self):
        p = Target(Program(("11", "01", "10", "", "001")), 2)
        for z in (0, 8, 157, encode_program(p), 1 << 200):
            for k in range(1, 12):
                q = 64**k
                r = 64 * scale(z) * q
                self.assertEqual(tint(z, k), r % 13)
                for j in range(k + 1):
                    wait = delay(z, j, k)
                    self.assertLess(wait + 1, 32)
                    self.assertEqual((32 * (r + 64**j) + wait) % 26, 0)
                for b in "01":
                    for fresh in (True, False):
                        active, period = brake(p, z, k, fresh, b)
                        self.assertLess(0, active)
                        self.assertLess(active, period)
                        self.assertEqual(2 * r, period * (q // 64))
        self.assertEqual(extra(157), 0)

    def test_long(self):
        p = Target(Program(("110", "011", "101", "11", "10")), 4)
        for z in (0, 157, encode_program(p)):
            rows = replay(p, "11", 48, z)
            self.assertEqual(len(rows), 48)
            self.assertGreater(rows[-1].strobe, 2**300)
            self.assertTrue(any(row.gate for row in rows))
            self.assertTrue(all(a.strobe + 64 <= b.strobe for a, b in zip(rows, rows[1:])))

    def test_many(self):
        self.assertGreater(check(4), 1000)

    def test_synchronized_replay(self):
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / "sync"
            build(exe)
            rows, stats = native(exe, EXAMPLE, "1")
            self.assertEqual(rows, [
                Visit(65537, 2097187, "1", False),
                Visit(4246617, 135891769, "1", True),
                Visit(4250841, 136026925, None, False),
            ])
            self.assertEqual((stats.farthest, stats.record, stats.timer), (64, 64, 64640))
            self.assertGreater(stats.reads, 10**8)
            empty, _ = native(exe, EXAMPLE, "")
            self.assertEqual(empty, [Visit(1025, 32813, None, False)])
            negative, _ = native(exe, EXAMPLE, "0")
            self.assertFalse(any(row.gate for row in negative))
            direct, _ = native(exe, Target(Program(("",)), 0), "1")
            self.assertTrue(direct[0].gate)
            with self.assertRaises(ValueError):
                native(exe, EXAMPLE, "0", limit=30_000)
