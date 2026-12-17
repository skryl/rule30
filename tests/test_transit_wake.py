import unittest
from itertools import product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.sense.transit_sense import source
from research.transit.wake.transit_wake import calibrate, compile_receiver, replay, replay_blank


class WakeTest(unittest.TestCase):
    def test_calibration_and_twin(self):
        for carrier, taps in ((False, (3, 8, 29, 400)), (True, (30, 118))):
            c = calibrate(carrier)
            self.assertEqual(c.taps, taps)
            t = max(c.locks)
            self.assertEqual({c.read(t+c.unit*q) for q in range(2**len(taps))},
                             set(range(2**len(taps))))
            for i, j in enumerate(taps):
                p = c.unit << i
                for u in range(c.locks[i], c.locks[i]+4*p):
                    r = c.rows[u]
                    pulse = r >> (j-2) & 1
                    old = r >> j & 1
                    self.assertEqual(r >> (j-3) & 7, 3*pulse)
                    self.assertEqual(c.rows[u+1] >> j & 1, old ^ pulse)
                    self.assertEqual((r ^ c.rows[u+p]) & ((2 << j)-1), 1 << j)
                    if u > c.locks[i]+p:
                        self.assertEqual(c.rows[u+1] >> (j+2) & 1, 1-old)
                        probe = c.rows[u+1] >> (j+3) & 1
                        self.assertEqual(c.rows[u+2] >> (j+3) & 1, old & (1-probe))

    def test_nonlinear_pulse(self):
        c = calibrate()
        for i in (2, 3):
            j = c.taps[i]
            truth = {}
            seen = set()
            for t in range(600, 632):
                pulse = c.rows[t] >> (j-2) & 1
                word = c.read(t)
                phase = word % (1 << i)
                self.assertEqual(truth.setdefault(phase, pulse), pulse)
                seen.add((pulse, word >> i))
            self.assertEqual(len(truth), 1 << i)
            self.assertEqual(sum(truth.values()) % 2, 1)
            self.assertEqual(len(seen), 2 << (4-i))

    def test_boolean_commands(self):
        x, y = source(6).phases[50], source(6).phases[112]
        for g in range(16):
            for level in (0, 1):
                p = compile_receiver(x, y, 128, level & g, ((g & 1, g),), level)
                self.assertEqual(p.arrival, 16)
                for b, v in enumerate((x, y)):
                    replay(p, v, b, "python", 36)

    def test_stationary_buffer(self):
        replay_blank("python")

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        replay_blank()
        src = source(9)
        x, y = src.phases[256], src.phases[769]
        self.assertEqual((x ^ y) % (1 << 23), 0)
        for low, w in product((0, 1), ((), ((1, 7), (0, 6)))):
            p = compile_receiver(x, y, 1024, low, w)
            self.assertEqual(p.arrival, 12)
            for bit, value in enumerate((x, y)):
                replay(p, value, bit)


if __name__ == "__main__":
    unittest.main()
