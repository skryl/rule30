from itertools import product
from unittest import TestCase

from research.double_relay.joint.double_relay_joint import (
    Observation, STOCK, contact, line, location, start, taps, trace,
)
from research.double_relay.orbit.double_relay_orbit import _advance, _schedule
from research.general.orbits.orbits import sample


def expected(x, y, steps, mask=None):
    pc = "test"
    for i in range(steps+1):
        yield Observation(256*(i//2)+i%2, pc, x, y if mask is None else y & mask)
        if pc == "test":
            pc, x = ("addY", x-1) if x else ("reset", x)
        elif pc == "addY":
            y += 1
            pc = "test"
        else:
            x += 1
            pc = "test"


class JointTest(TestCase):
    def test_contacts(self):
        # j=2 with C,B,A and enough extra eastern bits to check both alignments.
        for side, q, raw, tail in product(range(2), range(2), range(8), range(4)):
            pattern = 19+8*q if side else 9+4*q
            local = raw+(pattern << 3)+(tail << (7+side))
            hit = contact(local, 2, side)
            flip = contact(local ^ (1 << (5+side)), 2, side)
            a = raw >> 2
            b = raw >> 1 & 1
            self.assertEqual(hit.control, q)
            self.assertEqual(hit.opening, a+2*(b ^ (side & a)))
            self.assertEqual(hit.opening, flip.opening)
            self.assertEqual(hit.closing, (hit.opening+(1-2*side)*q) % 4)
            self.assertEqual(hit.active ^ flip.active, a ^ side)
            self.assertEqual(hit.branch ^ flip.branch, 1)

    def test_dyadic_contacts(self):
        states, halo, distances = _schedule(STOCK, 512, 6, 64)
        self.assertEqual(distances, (1, 2, 4, 10, 11, 13))
        for i, d in enumerate(distances):
            delay, side = divmod(d, 2)
            for m, state in enumerate(states[::1 << i]):
                x = _advance(state, delay)
                hit = contact(x, halo-d, side)
                self.assertEqual(hit.control, delay % 2)
                self.assertEqual(hit.active, hit.control & (1-m % 2))
                self.assertEqual(hit.branch, hit.control ^ (m % 2))

    def test_physical_reload(self):
        for q, y in product(range(2), range(4)):
            windows = [(t, t-2, 22) for t in (0, 1, 2, 4, 256, 258)]
            _, (initial, pc, early, late, again, reloaded) = sample(
                line(q, y), windows, backend="python")
            self.assertEqual(int(initial[2:][::-1], 2), STOCK+8*q)
            self.assertEqual(int(pc[2]), 0)
            self.assertEqual(int(pc[3]), 1-q)
            self.assertEqual(int(again[2:][::-1], 2), STOCK+8*(1-q))
            self.assertEqual((early[1], late[0]), (again[1], reloaded[0]))
            self.assertEqual(int(again[:2], 2), (y+q) % 4)
            _, (changed,) = sample(line(q, y), [(4, 2, 1)], backend="python",
                                    flip=location(0, "low"))
            self.assertEqual(int(changed) ^ int(late[0]), q)

    def test_independent_inputs(self):
        for y in range(10):
            a, b = line(0, y), line(1, y)
            self.assertEqual(a.start, -4096*(y//4)-3)
            self.assertEqual(a.start, b.start)
            diff = [i+a.start for i, (s, t) in enumerate(zip(a.data, b.data)) if s != t]
            self.assertEqual(diff, [3])
            for r in (a, b):
                self.assertEqual(r[-1]+2*r[-2], y % 4)
                self.assertEqual(r[r.start], 1)
                self.assertEqual(r.left, r.right)
                self.assertEqual(r.left, "0")

    def test_instruction_trace(self):
        for x, y in product(range(2), (0, 1, 3, 4, 9)):
            self.assertEqual(trace(x, y, 13, backend="python"), tuple(expected(x, y, 13)))
            self.assertEqual(start(x, y).start, -1024*y-512*x)
            for w in (1, 3, 5):
                self.assertEqual(trace(x, y, 13, width=w, backend="python"),
                                 tuple(expected(x, y, 13, (1 << w)-1)))
        self.assertEqual(taps(10), (1, 2, 4, 10, 11, 13, 15, 17, 19, 23))

    def test_physical_forks(self):
        for q, y, i in product(range(2), (0, 2, 7), (0, 1, 3)):
            steps = 4*i+8
            original = tuple(expected(q, y, steps))
            for edit in ("control", "low", "high"):
                actual = trace(q, y, steps, edit=(i, edit), backend="python")
                a, b = (y+i) % 2, (y+i) // 2 % 2
                base = 4*(y//4)+i
                alt = base+((a ^ (edit == "low"))+2*(b ^ 1)-base) % 4
                self.assertNotEqual(alt, y+i)
                control = edit == "control"
                future = tuple(expected(q ^ control, y+i if control else alt, 8))
                for j, obs in enumerate(actual):
                    if j < 4*i+(1 if control else 2):
                        self.assertEqual(obs, original[j])
                    else:
                        self.assertEqual(obs[1:], future[j-4*i][1:])

    def test_bad_requests(self):
        for x, y in ((2, 0), (1, -1), (0, 1.5)):
            with self.assertRaises(ValueError):
                trace(x, y)
        with self.assertRaises(ValueError):
            trace(1, 1, width=0)
        with self.assertRaises(ValueError):
            trace(0, 1, width=3, edit=(1, "low"))
        with self.assertRaises(ValueError):
            trace(0, 1, edit=(2, "control"))
