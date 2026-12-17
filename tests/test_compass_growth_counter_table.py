import itertools
import unittest

from research.compass_growth.counter_table.compass_growth_counter_table import (
    EXAMPLE, State, Window, encode, header, intervene, level, observe, plan, raw, replay,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import distances


class GrowthTableTests(unittest.TestCase):
    def test_program(self):
        path = list(replay(EXAMPLE, State(0, 1, 0), 7))
        self.assertEqual([v.date for v in path], [
            268453766, 68853704715, 17592190285837, 4504699206336527,
            1153027057723998226, 295152408796164128788, 75558440186941523623958,
        ])
        self.assertEqual([v.read.state.pc for v in path], [0, 1, 0, 2, 3, 2, 4])
        self.assertEqual([v.read.bit for v in path], [0, 1, 1, 0, 1, 1, 1])
        self.assertEqual([v.read.alarm for v in path], [False]*6+[True])
        for v, w in zip(path, path[1:]):
            self.assertLess(v.date+1, w.date)
            self.assertEqual(v.read.target, w.read.state)
        self.assertEqual(path[-1].read.target, State(4, 1, 0))

    def test_program_terminates_or_grows(self):
        for axis in "XY":
            cycle = (("dec"+axis, 0, 1), ("inc"+axis, 0))
            visits = list(replay(cycle, State(0, 0, 0), 7))
            self.assertEqual([v.read.bit for v in visits if v.read.state.pc == 0],
                             [1, 0, 1, 0, 1])
            self.assertFalse(any(v.read.alarm for v in visits))
            growth = (("inc"+axis, 0),)
            visits = list(replay(growth, State(0, 0, 0), 6))
            self.assertEqual([v.read.state.x+v.read.state.y for v in visits], list(range(6)))
        halt = (("halt",),)
        c = State(0, 2, 1)
        for v in replay(halt, c, 3):
            self.assertTrue(v.read.alarm)
            self.assertEqual(v.read.state, c)
            self.assertEqual(v.read.target, c)

    def test_every_instruction_and_edit(self):
        for q, x, y in itertools.product(range(len(EXAMPLE)), range(3), range(3)):
            c = State(q, x, y)
            v, = replay(EXAMPLE, c, 1)
            a = v.read
            changed = v.post.flip(a.port)
            self.assertEqual(a.state, c)
            self.assertEqual(a.target, c.step(EXAMPLE))
            self.assertEqual(a.alarm, q == 4)
            self.assertEqual([j+1-len(v.post.suffix)
                              for j, (b, d) in enumerate(zip(v.post.suffix, changed.suffix))
                              if b != d], [a.port])
            alt, accepted = intervene(EXAMPLE, v)
            self.assertFalse(accepted)
            self.assertEqual(alt, observe(EXAMPLE, changed))
            self.assertEqual((alt.state, alt.bit), (c, 1-a.bit))
            self.assertFalse(alt.alarm)
            if q == 4:
                self.assertEqual(alt.target, c)
            elif q in (1, 3):
                self.assertEqual(alt.target, State(EXAMPLE[q][1], x, y))
            else:
                self.assertNotEqual(alt.target.pc, a.target.pc)
                self.assertEqual(alt.target.pc, EXAMPLE[q][1+alt.bit])
                self.assertEqual(alt.target.x, max(0, x-(q == 0 and not alt.bit)))
                self.assertEqual(alt.target.y, max(0, y-(q == 2 and not alt.bit)))

    def test_degenerate_and_non_degenerate_decrement(self):
        table = (("decY", 0, 0),)
        for y in range(3):
            v, = replay(table, State(0, 1, y), 1)
            other, _ = intervene(table, v)
            self.assertEqual(v.read.target == other.target, y == 0)

    def test_real_short_cones(self):
        for width in (0, 2**20, 2**32):
            for y in (0, 1):
                c = State(2, 0, y)
                launch = plan(EXAMPLE, c, width)
                h = launch.address
                a = h.prior//2
                p = h.radix//2
                self.assertEqual(h, header(len(EXAMPLE)-1, 2*launch.date))
                self.assertEqual(p, 1 << (h.prior+level(len(EXAMPLE)-1, y)))
                self.assertEqual(-h.ray, distances(p.bit_length())[-1])
                requests = []
                for t in (launch.date, launch.date+1):
                    u = a+(t-a) % (2*p)
                    requests.append((u, u+h.ray, 1-h.ray))
                requests.append((a+p, a+p+h.ray, 1-h.ray))
                _, (before, after, calibration) = sample(Row("1"), requests, "python")
                self.assertEqual(calibration[:h.distance], "1"+"0"*(h.distance-1))
                self.assertEqual(before, raw(launch, launch.date))
                self.assertEqual(after, launch.suffix(launch.date+1))
                self.assertEqual(after, raw(launch, launch.date+1))
                post = Window(2*launch.date+2, after)
                self.assertEqual(observe(EXAMPLE, post).state, c)

    def test_observation_ignores_padding_and_unread_cells(self):
        # The gap specification constrains only the edge and active suffix.
        table = (("incY", 0),)
        v, = replay(table, State(0, 0, 0), 1)
        for b in "01":
            word = "1"+b*(v.post.width-len(v.post.suffix))+v.post.suffix
            padded = Row("000"+word+"00", -v.post.width-3)
            self.assertEqual(Window.capture(table, padded), v.post)
            self.assertEqual(observe(table, v.post).target, State(0, 0, 1))

    def test_input_and_invalid_data(self):
        self.assertEqual(encode(State(0, 0, 0)), "1001000")
        self.assertEqual(encode(State(1, 2, 3)), "1101011011")
        for bad in ((), (("jump", 0),), (("decY", 0),), (("incY", 1),)):
            with self.assertRaises(ValueError):
                list(replay(bad, State(0, 1, 0), 1))
        for c in (State(5, 0, 0), State(0, -1, 0), State(0, 0, -1)):
            with self.assertRaises(ValueError):
                plan(EXAMPLE, c)
        for w in (Window(10, "1"), Window(2*plan(EXAMPLE, State(0, 0, 0)).date+2, "1")):
            with self.assertRaises(ValueError):
                observe(EXAMPLE, w)
