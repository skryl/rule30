"""Check moving zero detection and every read/write on the same light cone."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_hold as hold
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


def send(data, live):
    a, b = map(int, data)
    p, q = map(int, live)
    return f"{a ^ (b | p)}{b ^ (p | q)}"


class Held(unittest.TestCase):
    def test_common_panel(self):
        a = hold.install(0, 0, 50)
        b = hold.install(2, 0, 50)
        c = hold.install(2, 1, 50)
        self.assertEqual(a.start, route.J-50)
        self.assertEqual(a.data[:50], c.data[:50])
        x = cone(a, a.start, a.start+len(b.data))
        self.assertEqual([a.start+i for i, (v, w) in enumerate(zip(x, b.data)) if v != w],
                         [15702, 15702+2*48904])
        self.assertEqual(len(a.right), 12226)

    def test_clock(self):
        self.assertEqual(hold.taps(5), (4, 6, 8, 9, 13))
        self.assertEqual(hold.front(0, 60), 0)
        for k in (1, 2, 3, 4, 8):
            lowest = (k & -k).bit_length()-1
            first = (4, 6, 8, 9)[lowest]
            self.assertEqual(hold.front(k, first+1), 1 << first)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_stages(self):
        taps = (4, 6, 8)
        for c in (0, 1):
            traces = [hold.replay(k, c, 12) for k in range(5)]
            for k, trace in enumerate(traces):
                self.assertEqual(trace.data, hold.expected(k, 12))
                self.assertEqual(trace.live[0], f"0{c}")
                self.assertEqual(trace.change, (None, 3, 4, 3, 5)[k])
                lanes = (trace.data, trace.live, trace.next_pair, trace.third)
                for x, y in zip(lanes, lanes[1:]):
                    self.assertEqual(y[1:], tuple(send(a, b) for a, b in zip(x[:-1], y[:-1])))
            for n, name in enumerate(("data", "live", "next_pair", "third")):
                def bit(k, i):
                    return getattr(traces[k], name)[i//2+n][1-i%2]
                for level, tap in enumerate(taps):
                    for k in range(len(traces)-(1 << level)):
                        later = k+(1 << level)
                        self.assertNotEqual(bit(k, tap), bit(later, tap))
                        for i in range(tap):
                            self.assertEqual(bit(k, i), bit(later, i))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_odd_tap_and_causal_edit(self):
        a = hold.replay(8, 0, 12)
        b = hold.replay(8, 1, 12)
        self.assertEqual((a.change, b.change), (5, 5))
        self.assertEqual((a.live[5], b.live[5]), ("10", "11"))
        self.assertEqual(a.live[6][1], b.live[6][1])
        edit = hold.replay(2, 0, 12, edit=3)
        other = hold.replay(2, 1, 12)
        self.assertEqual(edit.live[3], "00")
        self.assertEqual(edit.live[4:], other.live[4:])

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_stream_install(self):
        j, k, c, digits = 55121, 0, 1, (1, 3, 0, 2, 3)
        x = route.stream(j, k, digits, c)
        t = route.date(k)
        self.assertEqual(x.start, j-2*(t+len(digits)))
        self.assertGreaterEqual(x.start+len(x.data), j)
        self.assertIsInstance(x, Row)
        windows = [(t, j-t, 2)]+[(t+n, j-t-n-2, 2) for n in range(len(digits))]
        _, cells = sample(x, windows)
        self.assertEqual(cells, ["01"]+[f"{q:02b}" for q in digits])


if __name__ == "__main__":
    unittest.main()
