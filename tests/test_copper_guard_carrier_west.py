from unittest import TestCase, skipUnless

from research.copper_guard.carrier.copper_guard_carrier import listen
from research.copper_guard.west.copper_guard_carrier_west import arm
from research.general.orbits.orbits import EXE


class TestGuardWest(TestCase):
    def test_east_free(self):
        for d in (2, 3, 18, 23):
            for tail in ("", "11", "101101010001", "1"*95):
                for a in "01":
                    x = arm(d, a+tail)
                    _, trace, hits = listen(x, d+60, backend="python")
                    self.assertEqual(trace[:d+1], "0"*d+a)
                    self.assertEqual(hits, [d-2] if a == "1" else [])

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_ray(self):
        for d in (2, 111, 1024):
            for a in "01":
                x = arm(d, a+"0101011110001111")
                self.assertEqual(listen(x, d+80)[2], [d-2] if a == "1" else [])
                # The raw runner samples the edited tick before applying the flip.
                for t in sorted({0, d//2, d-1}):
                    _, _, hits = listen(x, d+80, flip=(t, d-t))
                    self.assertEqual(hits, [d-2] if a == "0" else [])
