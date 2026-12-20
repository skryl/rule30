"""Direct orbit comparisons for the two arithmetic steps and the causal handoff."""

from itertools import product
import unittest

from research.general.lamp_stop.double_borrow import load, replay
from research.general.orbits.orbits import EXE


def expect(bits, g, h, flip=None):
    initial, a, b = "", "", ""
    for i, c in enumerate(bits):
        q = int(c)
        r = q ^ g
        initial += str(r)
        r ^= (flip == i)
        a += str(r)
        b += str(r ^ h)
        g = r & (1-q)
        h &= 1-r
    return initial, a, b, (g, h)


class DoubleBorrow(unittest.TestCase):
    def check(self, bits, g, h, flip=None, **kwargs):
        z = replay(bits, g, h, flip=flip, **kwargs)
        self.assertEqual((z.incoming, z.first, z.second, z.flags), expect(bits, g, h, flip))
        self.assertEqual(z.relay, "".join("1" if q == "0" else "0" for q in z.first))
        if flip is None:
            n = 2**len(bits)
            a = int(bits[::-1] or "0", 2)
            self.assertEqual(int(z.first[::-1] or "0", 2), (a-g) % n)
            self.assertEqual(int(z.second[::-1] or "0", 2), (a-g-h) % n)
        return z

    def test_fixed_operand(self):
        for n in range(5):
            for bits in map("".join, product("01", repeat=n)):
                rows = [load(bits, g, h).data for g, h in product((0, 1), repeat=2)]
                self.assertEqual(len({r[:-6] for r in rows}), 1)
                self.assertEqual(len({r[-6:] for r in rows}), 4)
                self.assertEqual(len(rows[0]), 12*n+6)

    def test_small(self):
        for n in range(6):
            for bits in map("".join, product("01", repeat=n)):
                for g, h in product((0, 1), repeat=2):
                    self.check(bits, g, h, left="1101", right="001", j=-23, backend="python")

    def test_live_replacements(self):
        for bits in ("000000", "100000", "011000", "101101", "111111"):
            for g, h in product((0, 1), repeat=2):
                for i in range(len(bits)):
                    self.check(bits, g, h, i, j=19, left="100", right="110")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to exercise the full word")
    def test_long(self):
        for bits in ("0"*2048+"10", "1"+"0"*2049, "10110101"*256):
            self.check(bits, 1, 1)
            self.check(bits, 1, 1, 1023)


if __name__ == "__main__":
    unittest.main()
