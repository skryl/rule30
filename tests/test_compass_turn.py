from itertools import product
from unittest import TestCase

from research.compass.gray.compass_gray import Words, state
from research.compass.tally.compass_tally import Board, depth
from research.compass.turn.compass_turn import (clock, compare, install, read, replay, slots, step, stretch,
                          tag_pair, top, trial)
from research.general.orbits.orbits import cone


class TestCompassTurn(TestCase):
    def test_steps(self):
        for n in range(4096):
            u = state(n)
            j = depth(n)
            p = int(not (u.bit(j) or u.bit(j+1)))
            v = step(u)
            self.assertEqual(v.index(), trial(n, p))
            self.assertEqual([i for i in range(15) if v.bit(i) != u.bit(i)], [j+p])
            self.assertEqual(p, int((n >> (j+1)) % 4 == 0))

    def test_gate(self):
        for data, j in product(("", "0", "01"), range(6)):
            q = Board(0, data)
            a, b = slots(q, j)
            self.assertGreater(a, b)
            self.assertEqual(tag_pair(q, top(j)), (0, 1))
            table = set()
            for m in range(8):
                n = ((2*m+1) << j)-1
                x, y = state(n).bit(j), state(n).bit(j+1)
                old, new = tag_pair(q, n)
                table.add((x, y, old))
                self.assertEqual(new, old ^ int(not (x or y)))
                if new != old:
                    c, d = tag_pair(q, n, 1)
                    self.assertEqual(c, d)
            self.assertEqual(len(table), 8)

    def test_returns(self):
        _, log = replay(Words(0, 0), 4)
        self.assertEqual([(r.tick, r.words.index(), r.target) for r in log],
                         [(0, 0, 1), (78624, 3, 3), (874368, 12, 0), (1014624, 13, 1)])
        self.assertEqual(log[0].samples, ("01", "00"))
        self.assertEqual(log[-1].result, Words(1, 2))
        _, log = replay(Words(1, 1), 1, "0")
        self.assertEqual(log[0].target, 0)
        self.assertEqual(log[0].result, Words(0, 1))

    def test_patch(self):
        for data in ("", "1", "10"):
            q = Board(0, data)
            whole = q.encode(q.cap(), stretch(0))
            self.assertEqual(whole.start, q.distance()-2*(q.P*clock(0)+1))
            self.assertEqual(whole, install(q, 0, whole.start))
            left = q.ray(5)
            part = install(q, 0, left)
            self.assertEqual(part.data, cone(whole, left, q.distance()+len(q.header)))
            self.assertEqual(read(part, len(data), 4), (Words(0, 0), data))

    def test_reuse(self):
        _, event = compare(0)
        self.assertEqual(event.edit, (15264, 15249))
        self.assertEqual((event.second, event.read), (78624, 328608))
        self.assertEqual(event.stop, (1, 0))
        self.assertEqual(event.adjacent_xor, (1, 0))

    def test_depth(self):
        seen = set()
        n = 0
        while n < 65536:
            seen.add(n)
            n = step(state(n)).index()
        for j in range(0, 12, 2):
            self.assertTrue({top(j), top(j+2), (15 << j)-1, top(j+4)} <= seen)
            self.assertTrue(all(state(k).bit(j+1) for k in range(3 << j, 4 << j)))
            self.assertFalse(any(state(k).bit(j) for k in range(15 << j, 16 << j)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            top(-1)
        with self.assertRaises(ValueError):
            stretch(-1)
        with self.assertRaises(ValueError):
            replay(Words(0, 1), 0)
