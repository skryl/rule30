"""Check the independently generated signed lookup tape."""

from itertools import product
import unittest

from research.general.lamp_stop.octave_lookup import (
    Contact, Stage, horizon, install, pitch, program, replay, schedule, stations,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


def run_tape(plan, sign, flip=None):
    """Traverse all commands until site zero, without computing any address."""
    t = 2290
    i = stations(plan)
    sites = {stations(plan[k:]): k for k in range(len(plan)+1)}
    yield Contact(t, i, sign)
    if flip == 0:
        sign ^= 1
    for cmd in program(plan):
        if cmd == ".":
            t += 871 if sign else 905
            i -= 323 if sign else 289
            sign ^= 1
        else:
            t += 3742
            i -= 1241
            if cmd == "N":
                sign ^= 1
            elif cmd != "H":
                sign = int(cmd)
        if i in sites:
            yield Contact(t, i, sign)
            if sites[i] == flip:
                sign ^= 1
            if i == 0:
                return


class SignedLookup(unittest.TestCase):
    def check(self, plan, sign, flip=None):
        trail = tuple(schedule(sign, plan, flip))
        self.assertEqual(tuple(run_tape(plan, sign, flip)), trail)
        self.assertLessEqual(trail[-1].tick, horizon(plan))
        self.assertEqual(trail[-1].site, 0)

    def test_addresses(self):
        for data in words(3):
            for bit in "01":
                table = (bit+str(1-int(bit)))*len(data)+bit
                for sign in range(2):
                    self.check([Stage(data, table)], sign)

    def test_nested(self):
        for x, y, z in product("01", repeat=3):
            plan = [Stage(x, "110"), Stage(y, "100"), Stage("", z)]
            self.assertEqual(pitch(plan[2:]), 3)
            for flip in (None, 0, 1, 2):
                self.check(plan, 1, flip)

    def test_layout(self):
        a = install(1, [Stage("1", "101")])
        b = install(0, [Stage("1", "101")])
        c = install(1, [Stage("0", "100")])
        self.assertEqual(a.start, c.start)
        self.assertEqual(a.left, c.left)
        self.assertEqual(len(a.left), 40596)
        self.assertEqual(a.data[:-305], b.data[:-305])
        self.assertEqual(a.data[-305:], c.data[-305:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to test the physical replay")
    def test_direct(self):
        p = [Stage("", "0"), Stage("", "1")]
        for sign in range(2):
            _, route = replay(sign, p, scan=True)
            self.assertEqual(route[-1], Contact(20810, 0, 1))


if __name__ == "__main__":
    unittest.main()
