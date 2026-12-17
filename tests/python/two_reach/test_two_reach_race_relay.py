import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.two.five_arrival.two_five_arrival import record
from research.two_reach.race.two_reach_race import Job
from research.two_reach.race_relay import two_reach_race_relay as relay


FAST = INVERSE_EXE.is_file() and EXE.is_file()


def job(kind):
    return Job((I(kind),), State(0, 0, 0), 1)


class RelayTest(unittest.TestCase):
    def test_socket(self):
        for value in (0, 63, 64, 255):
            d = relay.Relay(value, 3)
            target = "10100011110101"
            base = relay.socket(d, target, "python")
            for n in (0, 1):
                x = Row(base+record(n, 1, 0, "python").data[7567:], -len(base))
                t = 680+d.handoff
                j = t-7751+166-16*d.width
                _, (out,) = sample(x, [(t, j-len(target), len(target)+2)], "python")
                self.assertEqual(out, target+str(int(n == 0 and value == 255))+"1")
        with self.assertRaises(ValueError):
            relay.Relay(16, 1)

    def test_duration(self):
        for h in (0, 1, 3):
            for n in (0, 1, 12345):
                w = relay.build(job("incX"), job("halt"), h, a=918, b=255, c=17,
                                n=n, stationary=True)
                self.assertLess(w.pad, 12928)
                self.assertEqual(w.ticks+w.pad, w.cells+2*w.pad)
                self.assertEqual(w.ticks+w.pad, 18704+7*len(w.commands)+
                                 142208*(w.a.count+w.c.count)+700*w.b.slots)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_decision_and_edit(self):
        x = job("halt")
        w = relay.build(x, x, 0, b=63, c=21)
        target = "00110011"
        self.assertEqual((w.ticks, w.cells, w.pad), (485833, 554606, 0))
        self.assertEqual(len(relay.program(w, target)), len(target)+w.cells)
        self.assertEqual(relay.replay(w, 0, target=target),
                         relay.Reading(1, 1, 3, 1, 568, 0, 63, 0, 20, 0))
        self.assertEqual(relay.replay(w, 0, target=target, flip=True),
                         relay.Reading(1, 1, 0, 0, 0, 1, 0, 1, 21, 0))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_live_controls(self):
        x = job("halt")
        for a, b in ((0, 62), (14, 63)):
            w = relay.build(x, job("incY"), 0, a=a, b=b, c=0)
            u, v = (relay.replay(w, q) for q in (0, 1))
            self.assertNotEqual(u.low, v.low)
            self.assertEqual(u.middle != v.middle, a == 0)
            self.assertEqual(u.high, v.high)
            self.assertEqual(u.outgoing, v.outgoing)
            self.assertEqual(u.count, 0)
            self.assertEqual(v.count, 568 if a == 0 else 0)


if __name__ == "__main__":
    unittest.main()
