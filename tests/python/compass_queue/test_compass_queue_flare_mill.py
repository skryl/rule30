import unittest

from research.compass_queue.flare_mill.compass_queue_flare_mill import (
    PROGRAM, V, clock, family, install, pending, pin, point, replay, stamp, station, tape,
)


class Mill(unittest.TestCase):
    def test_source(self):
        for n in range(10):
            live = tape(n)
            self.assertEqual(list(PROGRAM.states(live, 5))[-1], (0, live))
            for i in range(n+1):
                w = tape(n, i)
                k = station(n)+i
                end = 5*k+4
                q = [s for _, s in PROGRAM.states(w, end)]
                self.assertEqual(q[-2:], ["0", ""])
                self.assertTrue(all(q[t].startswith("1") for t in range(3, end-1, 5)))
                self.assertEqual(q[5*i+4][0], "1")
                writes = ""
                for t, s in enumerate(q[:-1]):
                    if s[0] == "1":
                        writes += PROGRAM.rules[t % 5]
                    if (t+1) % 5 == 0:
                        j = (t+1)//5-i-1
                        if 0 <= j <= n+1:
                            self.assertEqual(writes[5*(i+1):], "10"+V*j)
                            self.assertEqual(q[t+1], pending(n, j))
                            self.assertEqual(len(q[t+1]), len(live)+2)
                self.assertEqual(q[5*(i+n+2)+4][0], "1")
        self.assertTrue(all(stamp(t) < stamp(t+1) for t in range(1000)))

    def test_literal_input(self):
        for n in (0, 1, 2, 7):
            y = install(tape(n))
            self.assertEqual((y.start, len(y.data), len(y.left), y.right),
                             (9+286*station(n), 122+286*n, 143, "0"))
            for i in range(n+1):
                x = install(tape(n, i))
                self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
                edits = [j for j, (a, b) in enumerate(zip(x.data, y.data), x.start) if a != b]
                self.assertEqual(edits, [point(station(n)+i)])
                self.assertEqual((x[edits[0]], y[edits[0]]), (1, 0))

    def test_all_width_one_dates(self):
        y = replay(tape(1))
        self.assertEqual(y.column.find("00"), -1)
        self.assertTrue(all(a.triple is None and a.loss is None for a in y.readings))
        for i in range(2):
            x = replay(tape(1, i))
            self.assertEqual(x.edits, ())
            self.assertEqual(x.first_empty, 54+5*i)
            self.assertEqual([p.loss for p in x.readings],
                             [t+572*i for t in (39, 611, 1183, 1755, 5759)])
            self.assertTrue(all(p.triple+15 == p.loss for p in x.readings))
            self.assertEqual(x.column[:5759+572*i], y.column[:5759+572*i])
        self.assertEqual((clock(10), pin(10), clock(7), pin(7)), (2862, 2870, 2004, 2012))

    def test_late_intervention(self):
        x = replay(tape(1, 1), wait=3)
        self.assertEqual(x.edits, ((1716, 3167),))
        self.assertEqual(x.first_empty, 74)
        self.assertEqual([p.loss for p in x.readings], [2327, 2899, 3471, 4043, 8047])
        self.assertEqual(x.column[1716:], replay(tape(1, 1)).column)
        self.assertEqual(replay(tape(0, 0), backend="python"), replay(tape(0, 0)))

    def test_pending_vetoes(self):
        y = replay(tape(1), through=8127)
        for j in range(3):
            for b in (True, False):
                x = replay(tape(1, 1), wait=3, cancel=j, at_pin=b)
                p = 9-j
                self.assertEqual(x.edits[1], (572*(5+j)+24*b, pin(p) if b else point(p)))
                self.assertEqual(x.column, y.column)
                self.assertTrue(all(a.loss is None for a in x.readings if a.p <= p))
                self.assertEqual(x.readings[0].loss, 2327)
                if b and j == 2:
                    # The local pin can signal again after the downstream veto.
                    self.assertEqual(x.readings[-2].triple, 4050)

    def test_width_two(self):
        x = replay(tape(2, 1))
        self.assertEqual((x.readings[0].loss, x.readings[-2].loss, x.readings[-1].loss),
                         (611, 2899, 8047))

    def test_limits(self):
        for w in ("", "0", "0"*9, "01111011110111"):
            self.assertFalse(family(w))
            with self.assertRaises(ValueError):
                replay(w)
        for opts in ({"wait": -1}, {"cancel": 2}, {"at_pin": True}, {"through": 100}):
            with self.assertRaises(ValueError):
                replay(tape(0, 0), **opts)
        with self.assertRaises(ValueError):
            tape(3, 4)


if __name__ == "__main__":
    unittest.main()
