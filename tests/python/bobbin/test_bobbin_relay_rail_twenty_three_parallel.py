from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_parallel import (
    WORDS, bit, install, read, search, stamp,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import CLOCK, cycle


class TestTwentyThreeParallel(TestCase):
    def test_clock(self):
        self.assertEqual(len(set(WORDS)), 4)
        for i, word in enumerate(WORDS):
            phases = list(cycle(word, 372))
            self.assertEqual(phases[-1], WORDS[i ^ 1])
            self.assertEqual("".join(str(min(x >> 370, 2)) for x in phases[:-1]), CLOCK)
        for k in (0, 1, 12):
            for n in (0, 2, 19):
                t = stamp(k, n)
                self.assertEqual(t % 46, 0)
                self.assertEqual(t % (1 << (11*(28*k+34*n+54))), 2)
                self.assertLess(t+21, stamp(k, n+1))

    def test_complete(self):
        addresses = search()
        self.assertEqual(set(addresses), set(range(256)))
        a = "0011"
        b = "0101"
        for s in (0, 1):
            _, rows = read(0, s, a, b)
            self.assertEqual(read(0, s, a, b, backend="python")[1], rows)
            for i in range(4):
                for op, (tick, offset) in addresses.items():
                    self.assertEqual(bit(rows, i, tick, offset), op >> (4*s+i) & 1)
                n = s+int(a[i])+int(b[i])
                for t, left, right in ((5, 206, 112), (15, 47, 46)):
                    self.assertEqual(bit(rows, i, t, left)+2*bit(rows, i, t, right), n)
                self.assertEqual(bit(rows, i, 16, 47), 0 < n < 3)
                self.assertEqual(bit(rows, i, 17, 48), n != 3)

    def test_relay(self):
        args = (0, 1, "0", "1")
        _, x = read(*args)
        for offset in (46, 47):
            _, y = read(*args, diagnostic=(0, 15, offset))
            self.assertNotEqual(bit(x, 0, 16, 47), bit(y, 0, 16, 47))
            self.assertNotEqual(bit(x, 0, 17, 48), bit(y, 0, 17, 48))
        _, z = read(*args, diagnostic=(0, 16, 47))
        self.assertNotEqual(bit(x, 0, 17, 48), bit(z, 0, 17, 48))

    def test_invalid(self):
        for args in ((-1, 0, "0", "0"), (0, 2, "", ""), (0, 0, "1", "")):
            with self.assertRaises(ValueError):
                install(*args)
        with self.assertRaises(ValueError):
            read(0, 0, "", "")
