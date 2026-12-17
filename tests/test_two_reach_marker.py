from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two_reach.marker.two_reach_marker import (
    TABLE, Job, State, alarm, carry, commands, install, moves, raw, rotation, series,
)


class MarkerTest(TestCase):
    def test_two_positions(self):
        for x, y in product(range(9), repeat=2):
            self.assertEqual({j for j, v in enumerate(commands(x, y)) if v}, {1, 5*x+4, 5*y+5})
            for broad in (False, True):
                a, b = (5*x, 5*y+2) if broad else (5*x+2, 5*y+3)
                self.assertEqual({j for j, v in enumerate(moves(x, y, 9, broad)) if v}, {a, b})
        with self.assertRaises(ValueError):
            Job(0, 1, 1)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_unbounded_tape_and_current_decoder(self):
        for x, y in ((0, 0), (1, 0), (0, 3), (2, 2), (3, 1), (4, 5), (7, 1)):
            a, b = (install(x, y, v) for v in (False, True))
            self.assertEqual(a.start, b.start)
            self.assertEqual([i+a.start for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v], [7])
            self.assertEqual(len(a.left), 12238)
            w = max(x, y)+1
            for mode in (False, True):
                initial = State(3 if mode else 0, x, y)
                reply = mode ^ (y < x)
                stop = (max(x, y) if mode else min(x, y))+1
                r = raw(a, 5*(2*w+4), flip=(0, 7) if mode else None)
                self.assertEqual({j for j, v in enumerate(r.commands) if v}, {1, 5*x+4, 5*y+5})
                s = initial
                for n in range(w+4):
                    j = 5*n+4
                    done, value = r.flags(j)
                    self.assertEqual(done, s.pc in (8, 9))
                    self.assertEqual(done and value, s.pc == 8)
                    if n <= stop:
                        self.assertEqual(r.decode(j, w), s)
                    if n >= stop:
                        self.assertEqual((done, value), (True, reply))
                    s = s.step(TABLE).step(TABLE)

    def test_reusable_gates(self):
        for x, y in ((0, 0), (2, 0), (0, 2), (1, 1)):
            job = Job(x, y, 3)
            for r in range(4):
                self.assertEqual(carry(job, r), r ^ (2*int(y < x)))
            for s in range(5):
                self.assertEqual(rotation(job, s), (s+(y < x)) % 5)

    def test_release_steering(self):
        jobs = (Job(2, 0, 3), Job(0, 1, 2), Job(1, 1, 2), Job(2, 1, 4))
        for mode, edit in product((False, True), (None, 0, 1, 2, 3)):
            starts, r = series(jobs, mode, edit=edit)
            b = mode
            for i, (start, job) in enumerate(zip(starts, jobs)):
                self.assertEqual(r.flags(start-2), (b, True))
                b ^= edit == i
                stop = (max(job.x, job.y) if b else min(job.x, job.y))+1
                b ^= job.y < job.x
                for n in range(job.width+1):
                    done, value = r.flags(start+5*n+2)
                    self.assertEqual(done, n >= stop)
                    if done:
                        self.assertEqual(value, b)

    def test_stationary(self):
        for x, y in ((0, 0), (1, 0), (0, 1), (2, 1)):
            for n in sorted({0, min(x, y)+1, max(x, y)+1}):
                for edit in (False, True):
                    p = alarm(x, y, False, n, flip=edit)
                    mode = edit
                    accept = n > (max(x, y) if mode else min(x, y)) and (mode ^ (y < x))
                    self.assertEqual(p.hits, (p.date,) if accept else ())
