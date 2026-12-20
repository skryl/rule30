import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_resonance import (
    Sample, install, trace,
)
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE


class ResonanceTest(unittest.TestCase):
    def test_literal(self):
        x, n = 3, 225
        raw, root = install(x, n)
        bits = '01000'*x+'00100'+'0001000100'*n+'0000'
        self.assertEqual(raw.bits(root), bits)
        t = 0
        for row in trace(x, n, 8):
            self.assertEqual((row.consumed, row.length, row.cursor, row.front),
                             (t, len(bits), (t+len(bits)) % 5, int(bits[0])))
            bits, t = ''.join(TABLE[(t+i) % 5] for i, b in enumerate(bits) if b == '1'), t+len(bits)
        self.assertEqual(row, Sample(8, 9673, 1046, 4, 1))

    def test_affine(self):
        for x in range(5):
            for z in (*range(5), 10**9+3):
                for copies, idle, value in (
                    (5*z+2, 0, x+z+3),
                    (25*z+10, 1, x+1),
                    (125*z+100, 4, x+2*z),
                ):
                    rows = list(trace(x, copies, idle+4))
                    self.assertEqual([s.cursor for s in rows[:idle+2]], [4]*(idle+1)+[1])
                    self.assertEqual(rows[-1].front, value % 5 == 0)

    def test_delay(self):
        for k, idle in enumerate((0, 1, 4, 5, 7, 8, 11)):
            self.assertGreaterEqual(idle, 3*k//2)
            starts = [v.cursor for v in trace(0, 5**k, idle+1)]
            self.assertEqual(starts[:-1], [4]*(idle+1))
            self.assertNotEqual(starts[-1], 4)

    def test_input(self):
        for args in ((-1, 2, 4), (1, -2, 4), (1, 1, -4)):
            with self.assertRaises(ValueError):
                list(trace(*args))


if __name__ == '__main__':
    unittest.main()
