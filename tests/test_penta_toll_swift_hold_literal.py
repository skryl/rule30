import unittest

from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY
from research.penta.counter.penta_counter import encode
from research.penta_toll_swift.hold.penta_toll_swift_hold import LENGTH
from research.penta_toll_swift.hold.penta_toll_swift_hold_literal import OPTIONS, cards, interpreter, location, payload
from research.penta.triad.penta_triad import base


class HoldLiteralTests(unittest.TestCase):
    def test_all_roots_and_darks(self):
        code = interpreter()
        self.assertEqual(len(set(OPTIONS)), 16)
        for x in (0, 1, 2, 3, 5):
            w = base(encode(ENTRY, x, 0))
            bits = payload(x)
            self.assertEqual(len(bits), 32*len(w))
            self.assertEqual(bits.count("1"), len(w))
            self.assertEqual(bits[:16*len(w)], "0"*(16*len(w)))
            for epoch in range(2*len(w)+1):
                for rank, token in enumerate(OPTIONS):
                    j = epoch*code.period+code.root(token)
                    g, r = divmod(j, 3)
                    self.assertEqual((g % 27, r), (6, 2))
                    self.assertTrue(code.permit(j))
                    self.assertEqual(location(g), (0, 8+16*epoch+rank))
                    self.assertEqual(location(g+code.period//3), (0, 8+16*(epoch+1)+rank))
                    raw = bits[16*epoch+rank:16*epoch+rank+1] or "0"
                    self.assertEqual(raw == "1", code.seed_bit(w, j))

    def test_west_and_early(self):
        code = interpreter()
        self.assertEqual(location(6), (5, -1))
        self.assertEqual([j for j, c in enumerate(cards(21)) if c[2]], [20])
        for k in range(500):
            g = k+code.period//3
            t, i = location(g)
            if i == -1:
                self.assertEqual(t, LENGTH*(k//3)+(5, 8, 69545)[k % 3])
            self.assertLessEqual(t+abs(i-220)+300000, 3*LENGTH*g-344)
        with self.assertRaises(ValueError):
            location(0)


if __name__ == "__main__":
    unittest.main()
