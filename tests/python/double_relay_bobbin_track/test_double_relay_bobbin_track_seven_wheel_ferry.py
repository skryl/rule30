import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import windows
from research.double_relay_bobbin_track.post.double_relay_bobbin_track_post import CASES
from research.double_relay_bobbin_track.seven_wheel.double_relay_bobbin_track_seven_wheel import SLOT
from research.double_relay_bobbin_track.seven_wheel_ferry.double_relay_bobbin_track_seven_wheel_ferry import command, plan, replay
from research.general.orbits.orbits import EXE


class FerryTests(unittest.TestCase):
    def test_alignment(self):
        for d in (2, 3, 11, 987, 654321, 10**30+23, 2**516+34801):
            for rank in (1, 7, 1024, 4893352, 4893353, 10**17):
                tick = 1+(d+1234)*SLOT
                f = plan(rank, tick, d+246)
                self.assertLessEqual(2*f.wait, 3*rank+3)
                self.assertEqual(f.hops, d+f.wait)
                self.assertEqual(f.dock, tick+f.wait+64360*f.hops+187560*f.pads)
                self.assertEqual(f.dock+662, SLOT*f.turn+13577)
                self.assertEqual(f.dock+663, SLOT*f.turn+13578)
                self.assertEqual(f.dock+1035661, SLOT*(f.turn+1))
                self.assertEqual(SLOT*f.turn % 7, tick % 7)
                if rank >= 4893353:
                    self.assertEqual(f.pads, 0)
                if f.pads:
                    self.assertEqual(f.wait, 2)
                    self.assertLess(f.pads, 917504)

    def test_timing_envelope(self):
        # Both possible extremes of the tap bounds. No tap assumed.
        for c in windows("001", "0"*11, 635):
            if not c.index:
                continue
            for k in (1, 177):
                for site in c.bounds(k):
                    f = command(c, k, c.date(k)-site)
                    self.assertEqual(f.position, site)
                    self.assertEqual(f.turn*SLOT % 7, c.tick % 7)
                    self.assertGreater(f.tick, c.tick)

    def test_invalid(self):
        for args in ((0, 1, 400), (1, 9, 252), (1, 1, 247)):
            with self.assertRaises(ValueError):
                plan(*args)
        c = list(windows("001", "10", 4))[-1]
        with self.assertRaises(ValueError):
            command(c, 0, 99)
        with self.assertRaises(ValueError):
            replay("011", 1)
        with self.assertRaises(ValueError):
            replay(*CASES[0], lane=3)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_column(self):
        for case, tick, earlier, bit in zip(CASES, (129557, 129563), ("1110", "00100"), "01"):
            for flip in (False, True):
                trace = replay(*case, flip=flip)
                self.assertEqual(trace.earlier, earlier)
                self.assertEqual(trace.source, "0110"+bit)
                self.assertEqual(trace.time, tick)
                self.assertEqual(trace.line, str(int(bit)^int(flip))+"1")


if __name__ == "__main__":
    unittest.main()
