import unittest
from itertools import product
from random import Random

from research.track.chorus import track_chorus as chorus
from research.track.clock.track_clock import detect
from research.track.stack.track_stack import replay as stack


class TestChorus(unittest.TestCase):
    def test_relay(self):
        generator = Random(30)
        line = chorus.Relay()
        arrivals = set()
        for t in range(1000):
            source = generator.getrandbits(45) if t < 700 else 0
            arrivals.update(t+6*d for d in range(45) if source & (1 << d))
            self.assertEqual(line.tick(source), t in arrivals)

    def test_small_orbits(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                raw = chorus.replay(tape, rules, 700, "python")
                other = stack(tape, rules, 699, "python")
                openings = [(other.opening+1, -chorus.body(tape))]
                openings.extend((t+1, x) for t, x in other.completions)
                self.assertEqual(raw.openings, openings)
                expected = [t-6*x for t, x in openings if t-6*x <= 700]
                self.assertEqual(raw.arrivals, expected)

    def test_eight_phase(self):
        table = chorus.Program(chorus.table("00100"))
        self.assertEqual(chorus.alarms(table, "00000", 360), (201, [171, 181, 191]))
        self.assertEqual(chorus.alarms(table, "00100", 360), (361, []))
        latch = chorus.latch("010")
        self.assertEqual(chorus.alarms(latch, "00000", 360), (361, [211, 221, 261, 301, 341]))
        self.assertEqual(chorus.alarms(latch, "00100", 360), (361, []))
        dates = list(chorus.symbolic(latch, "00000", 500))
        for i in range(230, 440):
            self.assertTrue(list(detect(dates[i:i+61])))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            chorus.replay("0", ("1",), -1)
        with self.assertRaises(ValueError):
            list(chorus.symbolic(chorus.latch("010"), "", 1))

    @unittest.skipUnless(chorus.EXE.is_file(), "make orbit_fast")
    def test_actual_generated(self):
        a = chorus.replay("01", ("0", "10"), 66000)
        b = stack("01", ("0", "10"), 65999, "scalar")
        self.assertEqual(a.arrivals[:3], [419, 432, 5319])
        self.assertEqual(a.arrivals[-1], 65884)
        self.assertEqual(a.openings[1:], [(t+1, x) for t, x in b.completions])


if __name__ == "__main__":
    unittest.main()
