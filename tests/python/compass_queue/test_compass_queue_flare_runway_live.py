import unittest

from research.compass_queue.flare_runway import compass_queue_flare_runway as rw
from research.compass_queue.flare_runway_live import compass_queue_flare_runway_live as live
from research.general.orbits.orbits import sample


class RunwayLive(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(len({m.bits(w) for m in (rw, live) for w in m.DATES}), 14)
        for w in rw.DATES:
            x, y = rw.encode(w), live.encode(w)
            self.assertEqual(live.decode(x), (0, w))
            self.assertEqual(live.decode(y), (1, w))
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual([j for j in range(79) if x[j] != y[j]], [42, 46, 47, 53])

    def test_productive(self):
        moves = live.commands("10")
        self.assertEqual([a.tick for a in moves], [0, 4866, 4914, 316338, 319410])
        self.assertEqual([a.tape for a in moves], ["10", "010", "10", "010", "10"])
        self.assertFalse(any(a.marked for a in moves))
        for i, (phase, tape) in enumerate(live.PROGRAM.states("10", 1000)):
            self.assertEqual((phase, tape), (i % 2, "010" if i % 2 else "10"))

    def test_alarms(self):
        for w, date in live.DATES.items():
            r = live.replay(w)
            self.assertEqual(r.hits, () if date is None else (date,))
            self.assertEqual(r.launch, {"1": 610, "01": 6, "11": 4866}.get(w))

    def test_vetoes(self):
        self.assertEqual(sum(map(len, live.EDITS.values())), 4)
        for w, cells in live.EDITS.items():
            for label, flip in cells.items():
                r = live.replay(w, edit=label)
                self.assertEqual(r.flip, flip)
                self.assertFalse(r.hits)
                self.assertEqual(r.head, int(w == "11"))

    def test_generated(self):
        x = live.encode("1")
        cells = [(0, 74, 1), (610, 676, 1)]
        self.assertEqual(sample(x, cells, "python")[1], ["1", "1"])
        self.assertEqual(sample(x, cells, "python", flip=(0, 74))[1], ["1", "0"])
