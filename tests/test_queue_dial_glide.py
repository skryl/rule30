import unittest

from research.general.orbits.orbits import sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.gauge.queue_dial_gauge import Controls
from research.queue_dial.glide.queue_dial_glide import block, displacement, hop, lag, replay, site
from research.general.rule30.rule30 import Program, Row


class Glide(unittest.TestCase):
    def test_public_path(self):
        self.assertEqual(site(0), 0)
        for j in range(1, 7):
            t = block(j)
            self.assertEqual(site(t), site(t-1))
            self.assertEqual(site(t+1), site(t)+1)
            self.assertEqual(lag(t), j)
            self.assertEqual(hop(t+1), block(j+1)+1)

    def test_generated(self):
        p = Program(("1", "0"))
        low = replay(p, "01", 3, west=1)[1]
        high = replay(p, "10", 3)[1]
        self.assertEqual([d.high for d in low], [False, True, False])
        self.assertEqual([d.high for d in high], [True, False, True])
        self.assertEqual(low[2].state, high[2].state)
        self.assertEqual(low[2].state, Controls(8192, 65536, 0))
        a, b = low[2].probes[-1], high[2].probes[-1]
        self.assertEqual((a.index, a.offset, a.early, a.late), (169, 49153, 0, 1))
        self.assertEqual((b.index, b.offset, b.early, b.late), (169, 65537, 1, 0))
        self.assertEqual(a.start+6*8192, b.start+4*8192)

    def test_physical_period(self):
        p, w = Program(("1",)), "1"
        row = initial(p, w)
        z = displacement(p, w, row)
        shifted = Row(row.data, -z, row.left, row.right)
        first = replay(p, w, 1)[1][0]
        windows = []
        for probe in first.probes:
            d = probe.index-z
            period = first.state.front << d
            self.assertEqual(block(probe.index) % period, 0)
            for k, v in ((4, probe.early), (6, probe.late)):
                for u in (0, period, 2*period):
                    t = probe.offset+k*first.state.front+u
                    windows.append((t, t-probe.index, str(v)))
        windows.sort()
        _, bits = sample(shifted, [(t, i, 1) for t, i, _ in windows])
        self.assertEqual(bits, [v for _, _, v in windows])

    def test_empty_end(self):
        _, d = replay(Program(("0",)), "1", 5)
        self.assertEqual([e.high for e in d], [True, False])
