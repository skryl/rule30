import unittest

from research.double_relay.fold.double_relay_fold import (TABLE, State, answer, controller, dispatch, install,
                               replay, step, tape)
from research.general.orbits.orbits import sample


class FoldTests(unittest.TestCase):
    def test_exact_machine_and_all_labels(self):
        covered = set()
        for a, y in [(0, i) for i in range(8)]+[(1, 2), (2, 4), (3, 9), (2, 12)]:
            m = install(a, y)
            g = m.geometry
            self.assertEqual(g.capacity, len(tape(a, y)))
            self.assertLessEqual(g.capacity, 20*a+25*(y//4)+7)
            self.assertLessEqual(3*len(m.row.data), 365*g.capacity+456)
            self.assertLessEqual(3*g.date, 715*g.capacity+939)
            t = replay(m)
            self.assertEqual(t.points[0].state, State("first", a, y))
            self.assertEqual(t.points[-1].tick, g.horizon)
            for u, v in zip(t.points, t.points[1:]):
                self.assertEqual((u.tick+13, u.site-9), (v.tick, v.site))
                self.assertEqual(step(u.state), v.state)
            covered.update(p.state.pc for p in t.points)
            self.assertEqual(len(t.writes), 1+(a+y//4).bit_length())
            halt = answer(a, y)
            self.assertEqual(t.points[-1].state, State("halt" if halt else "spin", 0, 0))
            self.assertEqual(t.temporal, t.date if halt else None)
            self.assertEqual(t.temporal, t.spatial)
            self.assertEqual(t.missing, t.date+1 if halt else None)
            for w in t.writes:
                j = w.tick//13+1
                x = t.points[j].state.x
                self.assertEqual(t.points[j].state, State("scan", x, w.sent))
                self.assertEqual((t.points[j].tick, t.points[j].site), (w.tick+2, w.site-2))
                for i in range(x):
                    self.assertEqual(t.points[j+5*i].state, State("scan", x-i, 2*i+w.sent))
                if x:
                    self.assertEqual(t.points[j+5*x].state, State("first", 0, 2*x+w.sent))
        self.assertEqual(covered, set(TABLE))

    def test_one_cell_input(self):
        for a, y in ((0, 0), (1, 2), (0, 6), (2, 8)):
            m, n = install(a, y), install(a, y+1)
            self.assertEqual(m.geometry, n.geometry)
            self.assertEqual(m.row.data[:-2], n.row.data[:-2])
            self.assertEqual((m.row.data[-2:], n.row.data[-2:]), ("01", "11"))
            u, v = replay(m), replay(n)
            self.assertEqual([1-w.sent for w in u.writes], [w.sent for w in v.writes])
            self.assertEqual(u.temporal is None, v.temporal is not None)
        for n in range(10000):
            self.assertEqual(answer(0, n), n.bit_count() % 2)

    def test_every_physical_write(self):
        m = install(3, 9)
        t = replay(m)
        self.assertEqual((len(m.row.data), t.date), (10737, 21048))
        self.assertEqual([w.sent for w in t.writes], [1, 0, 0, 1])
        for i, d in enumerate(t.writes):
            e = replay(m, edits=(i,))
            self.assertEqual(e.edits, ((d.tick, d.site),))
            self.assertEqual(e.column[:d.tick+1], t.column[:d.tick+1])
            self.assertEqual(e.points[:d.tick//13+1], t.points[:d.tick//13+1])
            self.assertEqual(e.writes[:i], t.writes[:i])
            for a, b in zip(t.writes[i:], e.writes[i:]):
                self.assertEqual((a.tick, a.site, 1-a.sent), (b.tick, b.site, b.sent))
                j = a.tick//13+1
                x = t.points[j].state.x
                self.assertEqual(e.points[j].state, State("scan", x, b.sent))
                if x:
                    self.assertEqual(e.points[j+5*x].state, State("first", 0, 2*x+b.sent))
            self.assertEqual((e.temporal, e.missing, e.spatial), (None, None, None))

    def test_independent_clocked_windows(self):
        m = install(1, 0)
        for edits in ((), (0,), (1,), (0, 1)):
            t = replay(m, edits=edits)
            # Every clocked controller uses a single 235-site spacelike interval.
            windows = [(p.tick, p.site-216, 235) for p in t.points[:-1]]
            windows += [(j, 2, 1) for j in range(len(t.column))]
            windows.sort()
            _, bits = sample(m.row, windows, "python", flips=t.edits)
            values = dict(zip(windows, bits))
            self.assertEqual(t.column, "".join(values[j, 2, 1] for j in range(len(t.column))))
            for p in t.points[:-1]:
                n = m.geometry.capacity-p.tick//13
                packet = int(values[p.tick, p.site-216, 235][::-1], 2)
                event = controller(packet, (2-n) % 5, min(n, 10))
                self.assertEqual(event, dispatch(p.state))
            self.assertEqual(t.temporal, t.date if len(edits) % 2 == 0 else None)

    def test_invalid(self):
        for a, y in ((0, -1), (-1, 0), (False, 4)):
            with self.assertRaises(ValueError):
                install(a, y)
        m = install(0, 0)
        for edits in ((1,), (-1,), (0, 0)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)


if __name__ == "__main__":
    unittest.main()
