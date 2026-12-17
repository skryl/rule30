import unittest
from itertools import product

from research.double_tape.byte import double_tape_byte as byte
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Byte(unittest.TestCase):
    def test_all_bytes(self):
        for up, b, n in product(range(2), range(256), range(2)):
            row = byte.machine(0, n, b, up)
            x = row.window(row.origin+byte.LOW, 125)
            out = byte.sample(x)
            step = 1 if up else -1
            self.assertEqual((out.old, out.flag, out.new), (b, 1-n, (b+step*(1-n)) % 256))
            self.assertGreater(min(byte.margins(b, up, 1-n)), 0)
            alternate = byte.sample(x, force=(200, n))
            self.assertEqual(alternate.new, (b+step*n) % 256)

    def test_carry_chain(self):
        for up, n in product(range(2), range(2)):
            b = up*255
            out = byte.replay(0, n, b, up)
            for k in range(2, 7):
                changed = byte.replay(0, n, b, up, force=(byte.RAYS[k], 1-out.writes[k]))
                self.assertEqual(changed.writes[:k+1], out.writes[:k+1])
                self.assertEqual(changed.writes[k+1:], tuple(1-t for t in out.writes[k+1:]))

    def test_direct_physical_edit(self):
        s = byte.machine(0, 1, 255, 1)
        start = s.origin+94
        x = Row("".join(str(s[start+i]) for i in range(125)), start=start)
        checks = [(t, s.origin+t+r, 1) for t, r in zip(byte.CLOSE, byte.RAYS)]
        unchanged = sample(x, checks, "python")[1]
        self.assertEqual(unchanged, ["1"]*8)
        for i in range(2, 7):
            t = byte.CLOSE[i]
            altered = sample(x, checks, "python", flip=(t, s.origin+t+byte.RAYS[i]))[1]
            self.assertEqual(altered, ["1"]*(i+1)+["0"]*(7-i))

    def test_sparse_inputs(self):
        l, n = 10**70+1, 10**100
        s = byte.machine(l, n, 239, 1)
        self.assertEqual(s.left, 200+202*byte.FACTOR*l)
        self.assertEqual(s.endpoint-s.origin, 202+1818*byte.FACTOR*n)
        self.assertEqual((s[s.left], s[s.endpoint], s[200], s[s.origin+202]), (0, 0, 1, 1))
        self.assertEqual(byte.replay(l, n, 239, 1).new, 239)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            byte.machine(2, 1, 0, 0, spacing=1)
        with self.assertRaises(ValueError):
            byte.machine(0, 0, 256, 0)
        with self.assertRaises(ValueError):
            byte.replay(0, 0, 0, 1, force=(123, 0))


if __name__ == "__main__":
    unittest.main()
