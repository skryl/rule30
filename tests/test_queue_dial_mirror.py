import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.queue_dial.gauge.queue_dial_gauge import Controls
from research.queue_dial.glide.queue_dial_glide import block, site
from research.queue_dial.mirror.queue_dial_mirror import displacement, hide, initial, replay, sky
from research.general.rule30.rule30 import Program, Row


class Mirror(unittest.TestCase):
    table = Program(("11", "00"))

    def test_generated_shared_date(self):
        stop, live = (replay(self.table, w, 3, west=1)[1] for w in ("01", "10"))
        self.assertEqual(stop[0].probes[0].start, live[0].probes[0].start)
        self.assertNotEqual(stop[1].state, live[1].state)
        for data, head in ((stop, 0), (live, 1)):
            d = data[2]
            self.assertEqual(d.state, Controls(1024, 65536, 0))
            self.assertEqual(d.probes[0].start, block(52)+38912)
            self.assertEqual(len(d.probes), 6)
            p = d.probes[-1]
            self.assertEqual(p.start, block(57)+38912)
            self.assertEqual(site(p.start+4096), block(57)+43008-57)
            self.assertEqual((p.early, p.late), (1-head, head))
            self.assertEqual(d.high, bool(head))
            self.assertEqual(d.marker, head)
        self.assertEqual(list(self.table.states("01", 4))[-1][1], "")
        self.assertEqual(list(self.table.states("10", 4))[-1], list(self.table.states("10", 8))[-1])

    def test_western_phase(self):
        for i in range(-40, 41):
            self.assertEqual(sky(i+9), 1-sky(i))
        for w in ("01", "10"):
            r = initial(w)
            self.assertEqual(r.data, w+"01")
            self.assertEqual(hide(w, int(w[0])), "01")
            for i in range(-60, r.start):
                self.assertEqual(r[i], sky(i) ^ int(w[0]))

    def test_small_tables(self):
        for rules in product(("", "1", "0"), repeat=2):
            for word in ("01", "10", "00", "11"):
                replay(Program(rules), word, 2, west=3)

    def test_repeated_time(self):
        for w in ("01", "10"):
            r = initial(w)
            z = displacement(self.table, w)
            row = Row(r.data, r.start-z, r.left, r.right)
            first = replay(self.table, w, 1)[1][0]
            windows = []
            for p in first.probes[:4]:
                period = 1 << (len(r.data)+p.index-z)
                self.assertEqual(block(p.index) % period, 0)
                for k, v in ((4, p.early), (6, p.late)):
                    for u in (0, period):
                        t = p.offset+k*first.state.front+u
                        windows.append((t, t-p.index, str(v)))
            windows.sort()
            _, readings = sample(row, [(t, x, 1) for t, x, _ in windows])
            self.assertEqual(readings, [v for _, _, v in windows])
