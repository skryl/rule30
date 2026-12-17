import itertools
import unittest

from research.general.orbits.orbits import sample
from research.watch_head.contact.watch_head_contact import Source
from research.watch_head.route.watch_head_route import Gate, Pair, SWEEP, branch, count, replay, sweeps, write_at


def bits(n):
    return itertools.product((0, 1), repeat=n)


class Route(unittest.TestCase):
    def test_two_starts(self):
        for a, b in bits(2):
            taps = Source(f"1{a}{b}", 2).distances(14)
            for i in range(13):
                g = Gate(a, b, i)
                self.assertEqual(taps[i], g.gap+2*(1-g.g))
                self.assertEqual(taps[i+g.g], g.depth)
                self.assertLessEqual(write_at(g.gap), g.spacing)
                self.assertGreaterEqual(g.gap, i+1)
                self.assertLess(g.gap, g.depth)

    def test_recovery_and_branch(self):
        for a, b, old in bits(3):
            for i in (0, 1, 2, 3, 5, 8, 9):
                g = Gate(a, b, i)
                replay(g, old, 3, "01101", left="11")
                _, times = branch(g, old, 2, "101011", left="110")
                self.assertEqual(times, [0, g.period, 2*g.period])
        for i, d, k in ((3, 5, 7), (8, 23, 25), (9, 25, 27)):
            for a, b in bits(2):
                g = Gate(a, b, i)
                self.assertEqual((g.gap, g.depth), (d, k))

    def test_inactive_upper_words(self):
        raw = []
        for a, b in ((0, 0), (0, 1), (1, 0)):
            row = Gate(a, b, 9).row(1, "0111010", left="10")
            _, cells = sample(row, [(t, t-36, 36) for t in range(1025)])
            raw.append(cells)
        self.assertEqual(raw[0], raw[1])
        self.assertEqual(raw[0], raw[2])

    def test_control_diagnostics(self):
        for a, b, old in bits(3):
            for i in (8, 9, 10):
                g = Gate(a, b, i)
                d, t = g.gap, write_at(g.gap)
                row = g.row(old, "101101")
                _, early = sample(row, [(t, t-d, 1)], flip=(5, -2))
                new = old ^ g.g
                self.assertEqual(early, [str(1-new)])
                end = g.spacing
                read = end+d//2
                _, returned = sample(row, [(end, end-d, d+3), (read, read-d, 1)],
                                     flip=(t, t-d))
                self.assertEqual(returned, [str(1-new)+"0"*(d-1)+g.header,
                                            str((1-new) ^ (1-d%2))])

    def test_counter_code(self):
        for a, b in bits(2):
            for i in (0, 3, 5):
                count(Gate(a, b, i), 3, 4)
            gate = Gate(a, b, 3)
            replay(gate, 1, backend="python")
            branch(gate, 0, backend="python")
            count(gate, 1, 3, "python")

    def test_each_sweep(self):
        for data in bits(8):
            s = Pair(*data)
            _, (q, r, u) = sweeps(s, 2, "10011", left="101")
            self.assertEqual(q, s)
            self.assertEqual((r.chosen, r.other), (1-q.chosen, q.other))
            self.assertEqual((u.y, u.s, u.z), (q.y, q.s, q.z))
            if not s.g:
                self.assertEqual((u.v, u.w), (q.v, q.w))
                self.assertEqual(u.u, q.u ^ q.w ^ (q.z if q.s else q.y))
            if s.s:
                self.assertEqual(r.read, (1-r.chosen) ^ (s.g & r.other))
                if s.g or s.w:
                    self.assertEqual(u.output, s.output ^ r.chosen)

    def test_changing_the_selector(self):
        for data in bits(7):
            s = Pair(*data)
            end = SWEEP
            _, raw = sample(s.row(), [(end, end-29, 3)], flip=(15, 15-25))
            self.assertEqual(raw, [f"{s.z ^ s.g}{s.s ^ (1-s.g)}{s.y ^ (1-s.g)}"])

    def test_changing_the_selected_write(self):
        for a, b, y, z, w, v in bits(6):
            s = Pair(a, b, y, 1, z, w, v)
            j = -27 if s.g else -29
            k = -30 if s.g else -31
            r = s.advance()
            u = r.advance()
            _, cells = sample(s.row("1011"), [(SWEEP+15, SWEEP+15-29, 1),
                                               (2*SWEEP, 2*SWEEP+k, 1)],
                              flip=(SWEEP, SWEEP+j))
            self.assertEqual(cells, [str(1-r.read), str(1-(u.w if s.g else u.v))])

    def test_indefinite_interface(self):
        for a, y, z in bits(3):
            s = Pair(a, 1, y, 1, z, 1, 0)
            _, trace = sweeps(s, 8, "10111", left="100")
            for q, r, u in zip(trace[::2], trace[1::2], trace[2::2]):
                self.assertEqual((q.chosen, q.other), (s.chosen, s.other))
                self.assertEqual(q.s, 1)
                self.assertEqual(r.chosen, 1-q.chosen)
                self.assertEqual(u.output, q.output ^ r.chosen)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Gate(1, 2, 3)
        with self.assertRaises(ValueError):
            Gate(1, 0, -1)
        with self.assertRaises(ValueError):
            Gate(0, 0, 2).row(2)
        with self.assertRaises(ValueError):
            Gate(0, 1, 0).code(-1)
        with self.assertRaises(ValueError):
            sweeps(Pair(0, 1, 2, 1, 1, 0, 1))
        with self.assertRaises(ValueError):
            replay(Gate(0, 0, 1), 1, 0)
