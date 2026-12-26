from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_increment as inc
from research.general.orbits.orbits import EXE, sample


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class DuetMemory(TestCase):
    def check(self, m):
        x = inc.board("1"*m, 1, 1)
        u = inc.port.prepare(m, 1, 1, ())
        t = u.event-8+2552*m
        p = t+x.start
        rays = [(t, p+12, 1), (t+4, p+10, 1), (t+632, p+638, 1)]
        self.assertEqual(sample(x, rays)[1], ["1"]+[str(1-m % 2)]*2)
        self.assertEqual(sample(x, rays, flip=(t, p+12))[1], ["1"]+[str(m % 2)]*2)

    def test_even_odd(self):
        self.check(0)
        self.check(1)

    @skipUnless(environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_larger(self):
        for n in (2, 3, 7):
            self.check(n)


if __name__ == "__main__":
    main()
