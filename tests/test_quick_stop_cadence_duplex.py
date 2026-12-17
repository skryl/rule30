import unittest

from research.general.orbits.orbits import sample
from research.quick_stop.cadence_duplex.quick_stop_cadence_duplex import INPUT, SUPPORT, intervention, replay, seed
from research.quick_stop.free.quick_stop_free import install


class DuplexTests(unittest.TestCase):
    def test_literal(self):
        self.assertEqual(INPUT, (58, 54))
        self.assertEqual(seed("00"), SUPPORT)
        for w in ("00", "01", "10", "11"):
            for i, x in enumerate(INPUT):
                v = w[:i]+str(1-int(w[i]))+w[i+1:]
                self.assertEqual(seed(w) ^ seed(v), 1 << (x-1))
        with self.assertRaises(ValueError):
            seed("1")
        with self.assertRaises(ValueError):
            intervention("10", 1)

    def test_ordinary(self):
        for w, stop, empty in (("00", 428, 22), ("01", None, None),
                               ("10", 340, 55), ("11", 384, 99)):
            trace = replay(w)
            reference = replay(w, "python")
            self.assertEqual(trace.clock, reference.clock)
            self.assertEqual(trace.events, reference.events)
            self.assertEqual(trace.alarm, stop)
            if stop is None:
                self.assertEqual([e.tape for e in trace.events], ["01", "1", "1"]*5)
            else:
                self.assertEqual(trace.events[-1].tick, empty)
                self.assertEqual(trace.events[-1].tape, "")
            self.assertTrue(all(e.tick % 11 == 0 for e in trace.events))

    def test_half_lines(self):
        for w, t, y in (("10", 22, 0x510), ("01", 44, 0x511)):
            _, data = sample(install(seed(w)), [(t, 53+t, 64)], "auto")
            self.assertEqual(int(data[0][::-1], 2), y)
            true = replay(w, lap=0)
            reference = replay(w, "python", lap=0)
            self.assertEqual(true.events, reference.events)
            self.assertEqual(true.clock, reference.clock)
            self.assertEqual(true.alarm, None if w == "10" else 483)
            other = replay(w[::-1])
            self.assertEqual(len(true.events), len(other.events))
            for e, f in zip(true.events[2:], other.events[2:]):
                self.assertEqual(e.tick-t, f.tick-(66-t))
                self.assertEqual((e.pins, e.phase, e.tape, e.beats),
                                 (f.pins, f.phase, f.tape, f.beats))

    def test_late(self):
        for lap in (1, 2, 5):
            trace = replay("01", lap=lap, turns=3*lap+4)
            self.assertEqual(trace.events[-1].tape, "")
            self.assertEqual(trace.events[-1].tick, 352*lap+77)
            self.assertIsNone(trace.alarm)
