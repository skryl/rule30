import os
import random
import unittest

from research.tag_relay_apex.pin_twin import tag_relay_apex_pin_twin as t


class TwinTests(unittest.TestCase):
    def test_landings(self):
        self.assertEqual(tuple(map(t.sense, t.ENCODE)), tuple(range(4)))
        for i in range(16):
            for b in range(4):
                _, out = t.replay_landing(i, b, "01101"*7, right="010110")
                self.assertEqual(out, t.ARRIVE[4*i+b])

    def test_dual_tables(self):
        rng = random.Random(42518)
        for _ in range(16):
            table = tuple(rng.randrange(16) for _ in range(16))
            code = "".join(t.compile(table))
            for a, i in enumerate(t.ENCODE):
                for b in range(4):
                    result = t.switch.act(code, t.ARRIVE[4*i+b])
                    self.assertEqual(t.LIFT[result], table[4*a+b])

    def test_all_writes(self):
        for m in range(4):
            for a in range(4):
                i = t.PUT[4*m+a]
                self.assertEqual(t.sense(i), a)
                for b in range(4):
                    self.assertEqual(t.VALUES[t.STORE[4*a+b]], a+4*b)

    @unittest.skipUnless(os.environ.get("APEX_PIN_FULL"), "two stationary admissions")
    def test_readback(self):
        _, pins, taps = t.replay(1, 2, 3, left="0110", right="101")
        self.assertEqual((pins, taps), ((1, 2), "0111"))


if __name__ == "__main__":
    unittest.main()
