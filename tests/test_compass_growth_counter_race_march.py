import unittest

from research.compass_growth.counter_race.compass_growth_counter_race import encode as full_row
from research.compass_growth.counter_race_march.compass_growth_counter_race_march import (
    CHECK_X, CHECK_Y, COLLECT, EAST, FIRST_WEST, HALF, IDLE, PUT, STOP,
    TABLE, WEST, Watch, encode, endpoint, replay, tick,
)
from research.two_ray.overview.two_ray import State, validate


class TestMarch(unittest.TestCase):
    def test_split_and_crop(self):
        validate(TABLE, State(CHECK_Y, 0, 0))
        depth = 2250
        rows = {(x, y): encode(x, y, depth) for x in range(3) for y in range(3)}
        for (x, y), row in rows.items():
            self.assertEqual((row ^ rows[x, 0]) & ((1 << depth)-1), 0)
            self.assertEqual(row >> depth, rows[0, y] >> depth)
            self.assertEqual(row >> (depth-79), encode(x, y, 79))
        for x, y in ((0, 2), (1, 0)):
            full = full_row(3*x, 3*y)
            expected = sum(full[i] << (i+depth) for i in range(-depth, 16+429*y))
            self.assertEqual(rows[x, y], expected)

    def test_unrestricted(self):
        for x in range(4):
            for y in range(5):
                out = replay(x, y)
                events = out.events
                ybits = [e.bit for e in events if e.w.pc == CHECK_Y]
                xbits = [e.bit for e in events if e.w.pc == CHECK_X]
                if y <= x:
                    self.assertEqual((ybits, xbits), ([1]*y+[0], [1]*y))
                    self.assertEqual(out.first, 858*y+26)
                    self.assertEqual(events[-1].next_pc, STOP)
                    self.assertEqual(events[-1].tick+1, out.first)
                else:
                    self.assertEqual((ybits, xbits), ([1]*(x+1), [1]*x+[0]))
                    self.assertIsNone(out.first)
                    q = y-x
                    debits = [e for e in events if e.w.pc == COLLECT]
                    credits = [e for e in events if e.w.pc == PUT]
                    self.assertEqual([e.bit for e in debits], [0]*(q-1)+[1])
                    self.assertEqual([e.bit for e in credits], [1]*(q-1))
                    self.assertEqual([e.w.reader for e in debits], [286*i-23 for i in range(1, q+1)])

    def test_alternation(self):
        x, y, j = 1, 3, 3
        out = replay(x, y, j)
        a = [e for e in out.events if e.w.pc in (FIRST_WEST, WEST) and e.next_pc == EAST]
        self.assertEqual([e.w.reader for e in a], [-286*((y-x) << i) for i in range(j+1)])
        self.assertTrue(all(e.w.reader == e.w.scout for e in a))
        returns = [e for e in out.events if e.w.pc == EAST and not e.bit]
        self.assertEqual([e.tick for e in returns], [endpoint(x, y-x, i) for i in range(j+1)])
        self.assertTrue(all(e.w.reader == 0 and e.next_pc == WEST for e in returns))
        pairs = [e for e in out.events if e.w.pc in (EAST, HALF)]
        word = []
        for i in range(j+1):
            word.extend([1, 0]*((y-x) << i)+[0])
        self.assertEqual([e.bit for e in pairs], word)
        self.assertIsNone(out.first)

    def test_late_write(self):
        for x, y, j in ((0, 1, 0), (0, 2, 2), (1, 3, 2)):
            a, b = replay(x, y, j), replay(x, y, j, True)
            t = endpoint(x, y-x, j)
            self.assertEqual(b.change, t)
            self.assertEqual([e for e in a.events if e.tick < t], list(b.events[:-2]))
            normal = next(e for e in a.events if e.tick == t)
            first, second = b.events[-2:]
            self.assertEqual((normal.w, normal.bit, normal.next_pc), (first.w, 0, WEST))
            self.assertEqual((first.tick, first.bit, first.next_pc), (t, 1, HALF))
            self.assertEqual((second.tick, second.bit, second.next_pc), (t+1, 1, STOP))
            self.assertEqual(b.first, t+16)
            self.assertIsNone(a.first)

    def test_walker(self):
        # No remote start. The command is ignored unless both are at one site.
        w = tick(Watch(CHECK_X, wait=0, reader=3), 0)
        self.assertEqual((w.reader, w.scout, w.phase), (4, 0, IDLE))
        w = tick(Watch(CHECK_X, wait=0), 0)
        self.assertEqual((w.reader, w.scout, w.phase), (1, -1, 1))
        w = Watch(WEST, wait=0, phase=2)
        for k in range(22):
            w = tick(w, 1)
            self.assertEqual((w.scout, w.phase), (0, k-21))
        self.assertEqual(tick(w, 1).scout, -1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(-1, 0, 1)
        with self.assertRaises(ValueError):
            replay(1, 1, flip=True)
        with self.assertRaises(ValueError):
            replay(0, 1, -1)


if __name__ == "__main__":
    unittest.main()
