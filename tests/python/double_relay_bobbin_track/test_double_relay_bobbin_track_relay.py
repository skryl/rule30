import unittest

from research.double_relay_bobbin_track.relay import double_relay_bobbin_track_relay as relay


class RelayTests(unittest.TestCase):
    def test_both_entrances(self):
        observed = set()
        for d in range(6, 257):
            for b in (0, 1):
                # Low bit is the contact. Higher bits are eastward.
                x = b | (3 << d)
                for _ in range(relay.wait(d)):
                    x ^= (x >> 1) | (x >> 2)
                self.assertEqual(relay.bits(x, 4), relay.marker(d, b))
                observed.add(relay.marker(d, b))
        self.assertEqual(observed, {"0001", "1001", "0010", "1010"})

    def test_saturation(self):
        for n in (74, 200):
            west = relay.guard(n)
            self.assertEqual(west[-1], "1")
            for b in "01":
                x = [int(c) for c in west+b+"00"]
                future = "".join(str(a ^ (b | c)) for a, b, c in zip(x, x[1:], x[2:]))
                self.assertEqual(future[-34:-2], relay.bits(relay.PAD, 32))
                self.assertEqual(future[-2:], "01" if b == "1" else "10")

    @unittest.skipUnless(relay.EXE.is_file(), "make orbit_fast")
    def test_literal(self):
        gate = relay.chamber(relay.schedule("1", ("000001", ""), 6))
        high = relay.replay(gate)
        low = relay.replay(gate, flip=True)
        self.assertEqual((high.contact, high.first), ((379, 18837), 64523))
        self.assertEqual(high.collisions, (390, 646, 902))
        self.assertEqual((high.mark, low.mark), ("0001", "1001"))
        self.assertIsNone(low.first)

    @unittest.skipUnless(relay.EXE.is_file(), "make orbit_fast")
    def test_simultaneous_control(self):
        high, low = (relay.chamber(relay.schedule("000000"+b, ("",), 6)) for b in "10")
        u, v = relay.replay(high, backend="scalar"), relay.replay(low)
        w = relay.replay(low, flip=True)
        self.assertEqual(u.contact, v.contact)
        self.assertEqual((u.contact, u.first), ((253, 12947), 44247))
        self.assertEqual(u.before_flip[1:], v.before_flip[1:])
        self.assertNotEqual(u.before_flip[0], v.before_flip[0])
        self.assertIsNone(v.first)
        self.assertEqual((w.first, w.collisions, w.mark), (u.first, u.collisions, u.mark))

    def test_requirements(self):
        with self.assertRaises(ValueError):
            relay.chamber(relay.schedule("0", ("",), 2))
        with self.assertRaises(ValueError):
            relay.wait(5)


if __name__ == "__main__":
    unittest.main()
