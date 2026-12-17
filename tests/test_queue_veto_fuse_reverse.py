import unittest
from pathlib import Path

from research.general.orbits.orbits import sample
from research.queue_veto.fuse_reverse.queue_veto_fuse_reverse import bare, encode, panels, scheduled, weights
from research.queue_veto.fuseline.queue_veto_fuseline import first010

ROOT = Path(__file__).resolve().parents[1]/"Rule30"


class ReverseTests(unittest.TestCase):
    def test_panels(self):
        high, low = list(panels(1)), list(panels(0))
        self.assertEqual(high[6], high[12])
        self.assertEqual(sum(d for _, _, _, d in high[6:12]), 52)
        p, n, v, d = high[5]
        self.assertEqual((low[11][0], low[11][2] % (1 << n), low[11][3]), (p, v, d))
        checked = high[:12]+low[:11]
        lean = (ROOT/"QueueVetoFuseTrackReverseCycle.lean").read_text()
        for p, n, v, d in checked:
            self.assertIn(f"⟨{p},{n},{hex(v)},{d}⟩", lean)
            self.assertNotEqual(v % 32, encode(bare(p, 5)))

    def test_inverse_margin(self):
        loss, fare = weights()
        self.assertEqual((max(loss), max(fare)), (28, 79))
        for p, d in enumerate(loss):
            self.assertLessEqual(3*d+fare[(p-39-d) % 143], 26+fare[p])
        lean = (ROOT/"QueueVetoFuseTrackReverseField.lean").read_text()
        for values, width in ((loss, 5), (fare, 7)):
            self.assertIn(hex(sum(v << (i*width) for i, v in enumerate(values))), lean)

    def test_scheduled(self):
        for t in (0, 1, 4, 17):
            s = 123+39*t
            due = t+17+26*((s-6)//13)
            for value in (0, 1):
                row = scheduled(value, t)
                _, data = sample(row, [(t, s, 71)])
                self.assertEqual(data[0], str(value)+"".join(map(str, bare(86, 70))))
                _, trace = sample(row, [(i, 0, 1) for i in range(due+18)])
                self.assertEqual(first010("".join(trace)), due if value else None)
