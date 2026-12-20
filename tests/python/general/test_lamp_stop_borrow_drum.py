"""Exhaustive short scripts, repeated editing and the fixed exterior."""

from itertools import product
import unittest

from research.general.lamp_stop import borrow_drum as drum
from research.general.lamp_stop.borrow_script import Op, Sub
from research.general.orbits.orbits import EXE


class Drum(unittest.TestCase):
    def test_period_marker_and_far_west(self):
        self.assertEqual(drum.fit(drum.CLOCK*6)[::-1], drum.LEFT)
        self.assertEqual(drum.fit((drum.CLOCK*5)[:14])+"01", drum.MARKER)
        for jobs in [(), (Sub("0101"),), (Op(6, 0), Sub("00"), Op(14, 1))]:
            row = drum.install(jobs, 0)
            n = drum.epoch(jobs)
            self.assertEqual(row.start, -36*n)
            self.assertEqual(drum.fit(drum.play(jobs, 18*n+36)),
                             drum.LEFT[::-1]*2+row.data[:-2])

    def test_all_commands(self):
        for k, q, g in product(range(16), range(2), range(2)):
            jobs = (Sub("00"), Op(k, q), Sub("000"))
            b = k >> (g+2*q) & 1
            out = drum.replay(jobs, g, right="1011", j=k-4, backend="python")
            self.assertEqual(out.times, tuple(range(out.start, out.start+16, 3)) if b else ())
            self.assertEqual(out.control[out.start:], (("100" if b else "011")*6)[:16])

    def test_change_every_cycle(self):
        jobs = (Sub("000"), Op(7, 1), Sub("0000"))
        n = drum.epoch(jobs)
        for i in range(5):
            t = n+3*i
            out = drum.replay(jobs, after=36, flip=t, backend="python")
            self.assertEqual(out.times, tuple(range(t+3, n+37, 3)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for extended scans")
    def test_many_writes(self):
        jobs = [Sub("001"), Op(7, 0), Sub("000"), Op(6, 0)]*20
        out = drum.replay(jobs, after=6000)
        self.assertEqual(out.times, tuple(range(out.start, out.start+6001, 3)))
        silent = drum.replay(jobs+[Op(5, 0)], after=6000)
        self.assertFalse(silent.times)
