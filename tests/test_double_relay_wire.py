import unittest

from research.double_relay.wire.double_relay_wire import State, count, install, replay, room
from research.general.orbits.orbits import sample


def step(s):
    """Independent source machine, including the two distinct DECX labels."""
    pc, x, y = s
    if pc == "first":
        return State("second", x, y-1) if y else State("test", x, 0)
    if pc == "second":
        return State("first", x, y-1) if y else State("bypass", x, 0)
    if pc == "test":
        return State("bump", x-1, y) if x else State("halt", 0, y)
    if pc == "bypass":
        return State("first", x-1, y) if x else State("spin", 0, y)
    if pc == "bump":
        return State("first", x, y+1)
    return s


class WireTests(unittest.TestCase):
    def test_source_machine(self):
        for x in range(6):
            for y in range(7):
                m = install(x, y)
                g = m.geometry
                self.assertEqual(g.capacity, room(x, y))
                self.assertEqual(len(m.row.data), g.site-7)
                self.assertLessEqual(3*len(m.row.data), 365*g.capacity+456)
                self.assertLessEqual(3*g.date, 715*g.capacity+939)
                t = replay(m)
                self.assertEqual(t.points[0].state, State("first", x, y))
                for u, v in zip(t.points, t.points[1:]):
                    self.assertEqual(v.state, step(u.state))
                    if v.state.pc != "spin":
                        self.assertEqual((v.tick, v.site), (u.tick+13, u.site-9))
                halt = (x+y) % 2 == 0
                self.assertEqual(t.points[-1].state, State("halt" if halt else "spin", 0, 0))
                self.assertEqual(t.terminal, halt)
                self.assertEqual(t.spatial, g.date if halt else None)
                self.assertEqual(t.temporal, t.spatial)
                self.assertEqual(t.missing, g.date+1 if halt else None)
                self.assertEqual(len(t.writes), x)
                for i, d in enumerate(t.writes):
                    k = count(y)+3*i+1
                    self.assertEqual((d.tick, d.site), (13*k+11, g.site-9*k-7))
                    self.assertEqual(d.sign, (i+y+1) % 2)
                    self.assertEqual(t.points[k+1].state, State("first", x-i-1, d.sign))
                    self.assertEqual(t.points[k+1].zero, not d.sign)
                    self.assertEqual(t.points[k+1].site, d.site-2)

    def test_single_cell_input_and_common_capacity(self):
        for x, y in ((0, 0), (1, 4), (2, 2), (3, 6)):
            m, n = install(x, y, 24), install(x, y+1, 24)
            self.assertEqual(m.geometry, n.geometry)
            self.assertEqual(m.row.data[:-2], n.row.data[:-2])
            self.assertEqual((m.row.data[-2:], n.row.data[-2:]), ("01", "11"))
            u, v = replay(m), replay(n)
            self.assertEqual((u.date, len(u.digits)), (v.date, 24))
            self.assertEqual(u.terminal+v.terminal, 1)
            for a, b in zip(u.digits, v.digits):
                self.assertEqual(a.opening, b.opening)
                self.assertNotEqual(a.sign, b.sign)

    def test_fork_at_every_positive_record(self):
        for x, y in ((1, 0), (1, 3), (5, 4), (4, 7)):
            m = install(x, y, room(x, y)+1)
            u = replay(m)
            for i, d in enumerate(u.writes):
                v = replay(m, edits=[i])
                self.assertEqual(v.edits, ((d.tick, d.site),))
                self.assertEqual(u.column[:d.tick+1], v.column[:d.tick+1])
                k = count(y)+3*i+1
                self.assertEqual(u.points[:k+1], v.points[:k+1])
                self.assertEqual(v.points[k+1].state, State("first", x-i-1, 1-d.sign))
                self.assertNotEqual(u.points[k+1].zero, v.points[k+1].zero)
                for j in range(i+1, x+1):
                    h = count(y)+3*j
                    self.assertEqual({u.points[h].state.pc, v.points[h].state.pc},
                                     {"second", "test"})
                    self.assertEqual(u.points[h].state.x, v.points[h].state.x)
                self.assertEqual(u.terminal+v.terminal, 1)
                self.assertEqual(v.temporal, None if u.terminal else u.date)

    def test_cross_check_every_sample(self):
        m = install(2, 0)
        for changes in ([], [0], [1], [0, 1]):
            t = replay(m, edits=changes)
            windows = [(i, 2, 1) for i in range(len(t.column))]
            windows += [(d.tick, d.site, 1) for d in t.writes]
            windows += [(d.tick+2, d.site-2, 1) for d in t.writes]
            _, bits = sample(m.row, sorted(windows), "python", flips=t.edits)
            values = dict(zip(sorted(windows), bits))
            # The independent sampler observes a tick before applying edits.
            signs = "".join(str(d.sign) for d in t.writes)
            sent = "".join(str(d.sent) for d in t.writes)
            self.assertEqual("".join(values[u] for u in windows), t.column+signs+sent)
            self.assertEqual(t.terminal, 1-len(changes) % 2)

    def test_invalid(self):
        for x, y, cap in ((0, 0, 3), (1, 1, 6), (-1, 2, None), (0, -1, None)):
            with self.assertRaises(ValueError):
                install(x, y, cap)
        m = install(1, 0)
        for edits in ([-1], [1], [0, 0], [False]):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)


if __name__ == "__main__":
    unittest.main()
