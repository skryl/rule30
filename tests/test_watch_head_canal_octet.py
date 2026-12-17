import unittest
from itertools import product

from research.watch_head_canal.duplex.watch_head_canal_duplex import assemble, replay
from research.watch_head_canal.cable.watch_head_canal_cable import tick
from research.watch_head_canal.octet.watch_head_canal_octet import controls, phase_scan, raw, verify_source


class OctetTest(unittest.TestCase):
    def test_direct_source(self):
        for n in range(12):
            verify_source(n)

    def test_density(self):
        # All anti-periodic binary columns with the given half-lengths.
        shifts = (0, 1, 2, 4, 8, 63, 64, 127, 511, 2048)
        for h in range(1, 8):
            for half in product(range(2), repeat=h):
                _, hits = phase_scan(half, shifts)
                self.assertGreaterEqual(len(hits), 2)

    def test_absolute_sites(self):
        n = 3
        full = controls(raw(n))
        x = replay(1, 0x14, full)
        self.assertEqual((x.ray, x.first_loss, x.first_alarm), (4979, 9928, 9929))
        for i in range(n):
            pairs = controls(raw(n, i))
            self.assertEqual(pairs, controls(raw(n, i, 1)))
            y = replay(1, 0x14, pairs)
            self.assertIsNone(y.first_loss)
            self.assertEqual(y.registers, (1,)*(i+2) + (0,)*(n-i))
            for k, j in product(range(n+1), range(2)):
                z = replay(1, 0x14, pairs, change=(k, j))
                self.assertEqual(z.first_loss, 9928 if k == i+1 else None)

    def test_twins(self):
        n = 3
        base = -2048
        ray = 4979
        for i in range(n):
            x = assemble(1, 0x14, controls(raw(n)), base)
            y = assemble(1, 0x14, controls(raw(n, i)), base)
            for t in range(2+9*(i+1)):
                k, phase = divmod(t-1, 9)
                if phase == 0:
                    m = ray+1-7*k-base
                    if k <= i:
                        self.assertFalse((x ^ y) >> (m-18) & ((1 << 19)-1))
                    else:
                        self.assertEqual((x ^ y) & ((1 << (m+1))-1), 1 << (m-7))
                x, y = tick(x), tick(y)


if __name__ == "__main__":
    unittest.main()
