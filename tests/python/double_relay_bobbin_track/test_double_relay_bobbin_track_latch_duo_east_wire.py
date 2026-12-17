"""Independent arithmetic and small light-cone checks for western wires."""
from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import windows
from research.double_relay_bobbin_track.latch_duo_east_wire.double_relay_bobbin_track_latch_duo_east_wire import Wait, Wire, front, schedule


class WesternWire(TestCase):
    def test_wait(self):
        for width in range(20):
            for amount in (*range(100), (1 << 113)+width):
                c = Wait.cancel(width, amount)
                expected = -pow(7, -1, 1 << width)*amount % (1 << width)
                self.assertEqual(7*expected, (c.coefficient << width)-c.low)
                for m in (1, 2, 7, 13, 28, 143):
                    self.assertEqual(c.mod(m), expected % m)

    def test_all_phases(self):
        for unit in (1, 8, 32):
            for distance in (0, 1, 77):
                w = Wire(unit, 1+10*unit, distance)
                self.assertEqual(w.base, Wire(unit, 1+8*unit, distance).base)
                q = w.width+7
                slots = set()
                for phase in range(143):
                    patch = w.select(q, 600, phase)
                    slots.add(patch.slot)
                    k = ((w.base.coefficient << w.width)-w.base.low)//7 + (patch.slot << q)
                    t = w.tick+28*unit*k
                    self.assertEqual(patch.retry_mod(17), k % 17)
                    self.assertEqual(patch.launch_mod(15), t % 15)
                    x = t-w.lag-w.distance
                    self.assertEqual((38+x+39*(t+w.distance)) % 143, phase)
                    self.assertEqual(patch.phase(), phase)
                self.assertEqual(slots, set(range(600, 743)))

    def test_huge_slots(self):
        def goal(i, j):
            return 910*i-79*j

        def distance(i, j):
            return (1 << (1000+j)) if i % 3 else 7*i+j

        records = windows("001", "0"*11, 80, lambda i: i % 6)
        seen = set()
        prior = 0
        for c, copies in schedule(records, distance, goal):
            self.assertEqual(len(copies), c.copies)
            seen.add(c.head)
            last = 0
            for j, a in enumerate(copies):
                self.assertGreaterEqual(a.budget, prior)
                self.assertGreater(a.budget, a.wire.width)
                self.assertGreater(a.slot, last)
                self.assertGreaterEqual(a.slot, c.start(j))
                self.assertLess(a.slot, c.start(j)+143)
                self.assertEqual(a.phase(), goal(c.index, j) % 143)
                self.assertEqual(a.launch_mod(1 << 20), 1)
                self.assertEqual(a.launch_mod(7), c.tick % 7)
                k = a.retry_mod(1 << 13)
                self.assertEqual(((c.tick-1)//(4*c.unit)+7*k) % (1 << 13), 0)
                self.assertEqual(a.arrival_mod(7), (c.tick+distance(c.index, j)) % 7)
                self.assertEqual(a.post_mod(7),
                                 (c.tick-4*c.unit-2-distance(c.index, j)) % 7)
                prior, last = a.budget, a.slot
        self.assertEqual(seen, {"0", "1"})

    def test_seed(self):
        for b in (0, 1):
            for d in (0, 1, 2):
                _, bar, trace = front(b, d)
                eta = d+4*(1-b)
                self.assertEqual(bar, (0, b, b, 0))
                self.assertEqual(trace[:eta+3], (0,)*eta+(1, 1, 0))
        for b in (0, 1):
            stamp, bar, trace = front(b, flip=True)
            self.assertEqual(stamp, 262145+2*b)
            self.assertEqual(bar, (0, b, b, 0))
            self.assertEqual(trace[1], 1-b)
            self.assertEqual(trace.index(1), 1+b)

    def test_pair(self):
        # A dry two-column strip forces silence in its whole backward cone.
        for d in range(5):
            for u in range(1 << (2*d+2)):
                x = u
                heard = False
                for j in range(d+1):
                    heard |= bool(x >> (d-j) & 3)
                    x ^= (x >> 1) | (x >> 2)
                self.assertEqual(heard, bool(u))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Wait.cancel(-1, 100)
        with self.assertRaises(ValueError):
            Wire(32, 123, -1)
        with self.assertRaises(ValueError):
            Wire(1, 3, 1).select(0, 1, 2)
