from itertools import islice, product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double.live_paths.double_live_paths import read
from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import PACKETS, evaluate
from research.two_feedback.serial.two_feedback_serial import clock
from research.two_reach.dwell import two_reach_dwell as dwell
from research.two_reach.first import two_reach_first as first
from research.two_reach.pool.two_reach_pool import catalog


class DwellTest(TestCase):
    def test_padded_slot_permutations(self):
        p = (I("decX", 0, 1), I("halt"))
        t = first.release(1, 1)-1
        gates = tuple(dwell.slots(t))
        self.assertEqual(len(gates), 12)
        for pc, x, y in product(range(2), (0, 1, 10**50), (0, 1)):
            for gate in gates:
                w = gate.issue(p, pc, x, y)
                self.assertEqual(len(w) % 5, 0)
                if not gate.enabled(2, pc, x, y):
                    self.assertFalse(any(w))
                hit = gate.label == pc and all(read(p, x, y, a) for a in gate.tests)
                self.assertEqual([evaluate(w, z) for z in range(5)],
                                 [(z+hit) % 5 for z in range(5)])
            self.assertEqual(evaluate(dwell.stage(t, p, pc, x, y), 4),
                             0 if pc == 0 and x == 0 else 4)
        self.assertFalse(any(dwell.stage(t, (I("halt"),), 0, 0, 0)))

    def test_only_first_halt_hypotheses(self):
        releases = [tuple(dwell.slots(first.release(1, h)-1)) for h in range(6)]
        for x, y in product((0, 1, 3), repeat=2):
            accepted = set()
            for p in product(catalog(2), repeat=2):
                s = State(0, x, y)
                for h, gates in enumerate(releases):
                    hits = [g for g in gates if g.enabled(2, 0, x, y)
                            and all(read(p, x, y, a) for a in g.tests)]
                    self.assertEqual(len(hits), int(p[s.pc].kind == "halt"))
                    if hits:
                        accepted.add((h, hits[0]))
                        break
                    s = s.step(p)
            active = {(h, g) for h, gates in enumerate(releases) for g in gates
                      if g.enabled(2, 0, x, y)}
            self.assertEqual(active, accepted)
            self.assertLessEqual(len(active), len(catalog(2))**2)

    def test_live_rule30_slot_and_straight_samples(self):
        p = (I("decX", 0, 1), I("halt"))
        t = first.release(1, 1)-1
        gate, = [g for g in dwell.slots(t) if g.enabled(2, 0, 0, 0)
                 and all(read(p, 0, 0, a) for a in g.tests)]
        for table, x, expect in ((p, 0, True), (p, 1, False), (p[::-1], 0, False)):
            u = gate.issue(table, 0, x, 0)
            stops = tuple(len(u)+5*k for k in range(5))
            raw = first.replay(u+(0,)*20, stops)
            self.assertEqual(raw.commands, u+(0,)*20)
            self.assertEqual(raw.answers, (expect,)*5)

    def test_patch_and_period(self):
        for prefix in ((), (0,), (1,), (1, 0, 1), (1, 1, 0, 0, 1)):
            r = dwell.patch(prefix)
            self.assertEqual((r.start, len(r.data), len(r.left)), (-12418, 12426, 12238))
            w = prefix+(0,)*(100-len(prefix))
            self.assertEqual(r.data[-5708:], first.dense(w).data)
            self.assertEqual("".join(str(r[-1-i]) for i in range(5700, 40000)),
                             clock(40000)[5700:])
            _, readings = sample(r, [(195*j, 5-90*j, 1) for j in range(1, 8)])
            self.assertEqual(readings, [str(PACKETS[evaluate(w[:5], 4)] >> 5 & 1)]*7)

    def test_stream_and_invalid(self):
        p = (I("halt"),)
        self.assertEqual(tuple(islice(dwell.feed(p, 0, 2, 3), 50)), (0,)*50)
        for i in (-150, -2, -1, 0, 7, 8):
            self.assertEqual(dwell.cell(p, 0, 2, 3, i), first.dense((0,)*5)[i])
        with self.assertRaises(ValueError):
            tuple(dwell.slots(-1))
        with self.assertRaises(ValueError):
            tuple(dwell.stage(0, p, 0, -1, 0))
        with self.assertRaises(ValueError):
            dwell.patch((2,))
