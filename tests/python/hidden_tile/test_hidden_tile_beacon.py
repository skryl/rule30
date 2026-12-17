"""Independent ordinary-cell checks of the 15-site detector."""

from itertools import product
from pathlib import Path
import unittest

from research.hidden_tile.beacon import certificate as cert
from research.hidden_tile.beacon import hidden_tile_beacon as beacon


def scalar(s, a, b, edit=None, n=400):
    # At phase one, the origin of the tile is s-25. No calls to the
    # bit-parallel replay or its sensor are used in this comparison.
    initial = [int(c) for c in "00101111110010100101001110"]
    tile = [initial[i] ^ (initial[(i+1) % 26] | initial[(i+2) % 26])
            for i in range(26)]
    origin = -n
    x = [tile[(i-s+25) % 26] for i in range(origin, s+13+n)]
    x[s-origin] ^= a
    for k in (6, 8, 10):
        x[s+k-origin] ^= b
    values, first = [], None
    for t in range(n+1):
        if edit and t == edit[0]:
            x[edit[1]-origin] ^= 1
        if t in (8, 12, 13):
            values.append(x[s+(12 if t == 13 else 8)-origin])
        if first is None:
            for j in (0, 2, 4, 6, 8):
                if x[j-origin:j-origin+7] == [1, 1, 0, 0, 1, 1, 0]:
                    first = t
                    break
        x = [30 >> (4*l + 2*m + r) & 1 for l, m, r in zip(x, x[1:], x[2:])]
        origin += 1
    return first, tuple(values)


class FixedAlarm(unittest.TestCase):
    def test_scalar(self):
        for a, b, edit in product((0, 1), (0, 1), (None, (8, 61))):
            with self.subTest(a=a, b=b, edit=edit):
                self.assertEqual(beacon.hits(53, 1, 25, a+b*0x540, 400, edit),
                                 scalar(53, a, b, edit))

    def test_installation(self):
        for s in (53, 70, 126):
            rows = {ab: beacon.seed(-40, 205, s, 1, 25, ab[0]+ab[1]*0x540)
                    for ab in product(range(2), repeat=2)}
            for a, b in rows:
                self.assertEqual(rows[a, b] ^ rows[1-a, b], 1 << (s+40))
                self.assertEqual(rows[a, b] ^ rows[a, 1-b], 0x540 << (s+40))
                self.assertEqual((rows[a, b] >> (s+40)) & 1, a)
                self.assertEqual((rows[a, b] >> (s+46)) & 1, b)

    def test_gate(self):
        for s, a, b in product((53, 54, 106, 401), range(2), range(2)):
            r = beacon.gate(s, a, b)
            self.assertEqual((r.xor, r.carry, r.nand), (a ^ b, a & b, 1 ^ (a & b)))
            self.assertEqual(r.first is not None, bool(a & b))
            if r.first is not None:
                self.assertGreaterEqual(r.first, s-14)
                self.assertLessEqual(r.first, beacon.deadline(s))

    def test_sum_edit(self):
        for a, b in product(range(2), repeat=2):
            w = beacon.gate(53, a, b, alter_sum=True)
            self.assertEqual(w.xor, 1 ^ a ^ b)
            self.assertEqual(w.carry, (a & b) ^ (1-b))
            self.assertEqual(w.nand, 1 ^ (a & b) ^ b)
            self.assertEqual(w.first, 359 if (a, b) == (0, 1) else 321)

    def test_delay(self):
        for m in (0, 1, 3, 10):
            for b in range(2):
                v = beacon.after_wait(53, b, m)
                active = beacon.gate(53+17*m, 1, b).first
                self.assertEqual(v, active + 17*m if b else None)
        self.assertEqual(beacon.after_wait(53, 1, 10), 1685)

    def test_placements(self):
        self.assertEqual(beacon.alignments(53, 1), [(1, 25), (2, 25), (14, 9), (15, 9)])
        self.assertEqual(beacon.alignments(53, 5), [])

    def test_sensor(self):
        for at in (0, 2, 4, 6, 8):
            self.assertTrue(beacon.sensor(51 << at))
        self.assertFalse(beacon.sensor(51 << 9))
        self.assertFalse(beacon.sensor(51 << 10))

    def test_table(self):
        root = Path(__file__).resolve().parents[3]
        self.assertEqual((root/"Rule30"/"HiddenBeaconTable.lean").read_text(),
                         "\n".join(cert.lean()) + "\n")

    def test_parameters(self):
        with self.assertRaises(ValueError):
            beacon.gate(52, 0, 1)
        with self.assertRaises(ValueError):
            beacon.gate(53, 2, 1)
        with self.assertRaises(ValueError):
            beacon.after_wait(55, 0, -1)
