import unittest

from research.moving_reel.spark.moving_reel_spark import clock, encode
from research.general.orbits.orbits import EXE, first, sample


class SparkCausalTests(unittest.TestCase):
    def inspect(self, bits, backend):
        row = encode(bits)
        one = bits.index("1")
        two = bits.index("1", one+1)
        for n, armed in ((one, False), (two, True)):
            t = clock(n)
            before = sample(row, [(t, 6, 6)], backend)[1]
            self.assertEqual(before, ["010101" if armed else "010010"])
            for edited in (False, True):
                flip = (t, 9) if edited else None
                test = [(t+j, -2, 4) for j in range(21)]
                pins = sample(row, test, backend, flip=flip)[1]
                carry = sample(row, [(t+11, 6, 1)], backend, flip=flip)[1]
                self.assertEqual(carry, [str(int(armed != edited))])
                self.assertEqual([j for j, s in enumerate(pins) if s == "0011"],
                                 [20] if armed != edited else [])
        t = clock(two)
        self.assertIsNone(first(row, "0011", t+20, backend, site=-2, flip=(t, 5))[1])
        self.assertEqual(first(row, "0011", t+20, backend, site=-2, flip=(t, 4))[1], t+17)

    def test_contacts(self):
        for bits in ("11", "00101", "11011", "0100111"):
            self.inspect(bits, "python")

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native_delay(self):
        self.inspect("0"*17+"1"+"0"*41+"1011", "auto")
