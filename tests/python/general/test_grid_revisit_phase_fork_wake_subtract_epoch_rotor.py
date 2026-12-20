"""Literal register, stalled early reports and higher-stage carry cancellation."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch_rotor as rotor
from research.general.grid_revisit.grid_revisit_phase_fork import query
from research.general.orbits.orbits import EXE, cone
from research.hidden_tile.follow.hidden_tile_follow_phase import tick


class Rotor(unittest.TestCase):
    def test_transfer(self):
        clock = rotor.epoch.table.receiver()[1]
        for v, busy, c in product(range(8), range(2), range(2)):
            x = rotor.seed(v)
            goal = (v-busy) % 8
            east = (0x151011D0D480, 0x1C1038D480)[c]
            for t in range(272 if busy else 17):
                if busy:
                    pair = clock[(25+t) % 68]
                else:
                    pair = east & 3
                    east = tick(east)
                x = tick(x | (pair << 18)) & 0x3ffff
                if t == 15:
                    self.assertEqual(x & 2, goal & 2)
                if t == 16:
                    self.assertEqual(x & 1, goal >> 2)
            if busy:
                self.assertEqual(x, rotor.seed(goal))

    def test_single_request(self):
        for k in (0, 1, 3):
            idle, loaded = (rotor.open_row(1, 6, a) for a in (None, k))
            hi = loaded.start+len(loaded.data)+2*len(loaded.right)
            self.assertEqual(idle.start, loaded.start)
            lo = idle.start
            a, b = cone(idle, lo, hi), cone(loaded, lo, hi)
            changed = [i for i in range(len(a)) if a[i] != b[i]]
            self.assertEqual(changed, [query(4*k)-lo])
            self.assertEqual(a[changed[0]], "1")

    def verify(self, out, v, c=None):
        self.assertEqual(c, out.payload)
        for m, s in enumerate(out.steps):
            busy = c is None or m+1 < len(out.steps)
            w = (v-m) % 8
            self.assertEqual(s.more, busy)
            self.assertEqual(s.before, w)
            self.assertEqual(int(s.word[::-1], 2), rotor.seed(w))
            self.assertEqual(s.result, ((w-busy) % 8) >> 1)
        for i, p in enumerate(out.taps):
            for a, b in zip(out.windows, out.windows[1 << i:]):
                self.assertNotEqual(a[p], b[p])
                self.assertEqual(a[:p], b[:p])

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_words(self):
        a, b = "10", "01"
        first = rotor.epoch.start(len(a))
        x = rotor.install(a, b, 0, 6)
        y = rotor.install(a, a, 1, 6)
        self.assertEqual(x.data[:19], y.data[:19])
        self.assertEqual((x.left, x.right), ("0", "0"))
        self.verify(rotor.run(x, first, 2), 6, 0)
        self.verify(rotor.run(y, first, 0), 6, 1)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_edits(self):
        row = rotor.open_row(1, 3, 1)
        self.verify(rotor.run(row, 55318, 135), 3, 1)
        for m, pin in product((4, 5), rotor.AGES):
            out = rotor.run(row, 55318, 135, flip=(m, pin))
            v = (3-m) % 8
            delta = {"command": 1, "units": 6, "high": 4}[pin]
            for i, s in enumerate(out.steps):
                self.assertEqual(s.before, (3-i if i <= m else (v ^ delta)+m-i) % 8)
            self.assertEqual(out.payload, 1)
            self.assertEqual(out.steps[-1].more, 0)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_unbounded_carry(self):
        row = rotor.open_row(0, 7)
        ref = rotor.run(row, 55318, 129, terminal=False)
        self.verify(ref, 7)
        self.assertEqual(ref.taps[:3], (13, 16, 17))
        self.assertGreaterEqual(len(ref.taps), 8)
        for i in range(7):
            m = 1
            end = m+(2 << i)
            changes = rotor.cancel(row, ref, m, i)
            if i == 1:
                self.assertEqual(len(changes), 1)
            actual = rotor.run(row, 55318, end, terminal=False, changes=changes)
            p = ref.taps[i+1]
            self.assertNotEqual(ref.windows[end][p], ref.windows[m][p])
            self.assertEqual(actual.windows[end][p], ref.windows[m][p])
            site = rotor.adjacent(row, ref, m, i)
            self.assertEqual(len(site), 1)
            other = rotor.run(row, 55318, end, terminal=False, changes=site)
            self.assertEqual(other.windows[end][p], ref.windows[m][p])
            self.assertEqual(other.windows[end][:p-1], ref.windows[end][:p-1])


if __name__ == "__main__":
    unittest.main()
