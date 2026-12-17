import itertools
import unittest

from research.general.orbits import orbits
from research.general.rule30.rule30 import Row
from research.watch_head.slots import watch_head_slots as slots


class Slots(unittest.TestCase):
    def test_tails_and_decode(self):
        empty = slots.seed(0, 0)
        for u, v, h in ((0, 0, 0), (2, 0, 1), (3, 3, 5), (9, 8, 2)):
            x = slots.seed(u, v, h)
            self.assertEqual((x.left, x.right), (empty.left, empty.right))
            self.assertEqual((len(x.left), len(x.right)), (1, 372))
            s = slots.start(u, v, h)
            self.assertEqual(slots.decode(x), s)
            self.assertEqual(s.slots >> (u-v+1), h)
            self.assertEqual(slots.decode(Row('000'+x.data+x.right, x.start-3,
                                              x.left, x.right)), s)

    def test_taps(self):
        self.assertEqual([slots.distance(i) for i in range(10)],
                         [6, 7, 9, 10, 13, 14, 16, 20, 21, 23])

    def test_scratch_independent(self):
        for z, a, b, c in itertools.product((0, 1), repeat=4):
            lower = '10101'+f'{c}{a}{b}{z}'+'0'*5
            x = Row(lower+slots.base(0).data, 19)
            _, (bits,) = orbits.sample(x, [(46, 46+24, 9)])
            self.assertEqual(bits, f'{c^b^(a&(1-z))}{a^z}{b^(1-z)}{1-z}00000')

    def test_allocation_and_countdown(self):
        _, t = slots.replay(0, 0, steps=10)
        self.assertEqual([s.gap for s in t], [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4])
        self.assertEqual([s.u for s in t if not s.gap], [0, 1, 3, 6])
        self.assertEqual(t[-1], slots.State(10, 6, 31))
        self.assertEqual([s.ticks for s in t[6:9]], [184, 92, 46])

    def test_changed_second_charge(self):
        _, t = slots.replay(0, 0, 0, steps=3)
        _, u = slots.replay(0, 0, 2, steps=3)
        self.assertEqual([(s.u, s.v) for s in t[:3]], [(s.u, s.v) for s in u[:3]])
        self.assertEqual(t[-1], slots.State(3, 1, 7))
        self.assertEqual(u[-1], slots.State(4, 1, 15))
        self.assertEqual([s.ticks for s in t[:3]], [s.ticks for s in u[:3]])

    def test_ordinary_separation(self):
        # Reserving slot two changes ray 24 and no higher ray below 372.
        observations = [(t, t+24, 348) for t in range(201)]
        _, a = orbits.sample(slots.seed(0, 0), observations)
        _, b = orbits.sample(slots.seed(0, 0, 2), observations)
        for x, y in zip(a, b, strict=True):
            self.assertNotEqual(x[0], y[0])
            self.assertEqual(x[1:], y[1:])

    def test_nonzero_start_and_unused_data(self):
        _, trace = slots.replay(3, 1, 1, steps=7)
        self.assertEqual([s.slots for s in trace[:3]], [15]*3)
        self.assertEqual(trace[3], slots.State(7, 3, 31))
        self.assertEqual(trace[-1], slots.State(7, 7, 31))

    def test_interventions(self):
        for h in (0, 1, 3):
            for kind in ('slot', 'flag', 'scratch'):
                _, changed = slots.diagnose(0, h, kind)
                if h == 0 and kind == 'slot':
                    self.assertEqual(changed, (50, 76))

    def test_reference(self):
        a = slots.replay(1, 1, 1, 5, 'python')
        b = slots.replay(1, 1, 1, 5)
        self.assertEqual(a[1], b[1])

    def test_invalid(self):
        for u, v, h in ((1, 2, 0), (0, -1, 0), (0, 0, -1)):
            with self.assertRaises(ValueError):
                slots.seed(u, v, h)
        with self.assertRaises(ValueError):
            slots.replay(0, 0, steps=-1)
        with self.assertRaises(ValueError):
            slots.diagnose(0, edit='unknown')
        with self.assertRaises(ValueError):
            slots.decode(Row('0000'))


if __name__ == '__main__':
    unittest.main()
