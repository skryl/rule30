from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.two_reach.high.two_reach_high import TABLE, State, bucket, code, commands, install, tag, toy, trace, update
from research.two_reach.pair.two_reach_pair import GROW, LOOP


FAST = EXE.is_file() and INVERSE_EXE.is_file()


class HighTest(TestCase):
    def test_mask(self):
        for t in (1, 2, 3, 4, 9, 10**12):
            self.assertEqual(bucket(t, 0), bucket(t, t))
            values = sorted(set(range(6)) | set(range(max(0, t-3), t+4)))
            for program in (GROW, LOOP, TABLE):
                for pc, x, y in product(range(len(program)), values, values):
                    s = State(pc, x, y)
                    k, r = tag(t, s), code(t, s)
                    u = toy(t, k, r)
                    a, b = s.step(program), u.step(program)
                    v, w = a.step(program), b.step(program)
                    self.assertEqual((a.pc, v.pc), (b.pc, w.pc))
                    self.assertEqual((v.x-x, v.y-y), (w.x-u.x, w.y-u.y))
                    self.assertEqual(code(t, v), update(t, program, k, r))

    def test_arithmetic(self):
        for t, d in product((1, 2, 3, 9, 63), (0, 1, 4, 29)):
            s = State(0, 0, t+d)
            for n in range(4*t+2*d+12):
                self.assertEqual((s.x, s.y), (max(0, n//2+1-t-d), max(0, t+d-(n+1)//2)))
                self.assertEqual(code(t, s), int(n > 2*d+4*(t-1)+1)+2*int(n <= 2*d))
                self.assertEqual(update(t, TABLE, tag(t, s), 3), 3)
                s = s.step(TABLE).step(TABLE)

    @skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_literal_and_background(self):
        t, d = 2, 3
        word = commands(t, d)
        self.assertEqual([i for i, b in enumerate(word) if b], [60, 110, 115])
        x = install(t, d)
        self.assertEqual(len(x.left), 12238)
        self.assertEqual(x.start, -(180+12238*((939+633*len(word))//12238+1)))
        _, raw = sample(x, [(39*i, -18*i-1, 1) for i in range(len(word)+10)])
        self.assertEqual(tuple(map(int, raw)), word+(0,)*10)

    @skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_interventions(self):
        for t, d in ((1, 0), (2, 1), (3, 2)):
            last = 2*d+4*(t-1)+1
            pairs = last+9
            base = trace(t, d, pairs)
            self.assertEqual(base, tuple((int(k > last), int(k <= 2*d)) for k in range(pairs+1)))
            for k in range(2*d+1):
                self.assertEqual(trace(t, d, pairs, edit_x=k), base[:k+1]+((1, 1),)*(pairs-k))
            self.assertEqual(trace(t, d, pairs, edit_y=True),
                             base[:last+1]+((0, 1),)*(pairs-last))
