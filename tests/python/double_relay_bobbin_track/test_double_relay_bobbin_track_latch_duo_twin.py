from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo_twin.double_relay_bobbin_track_latch_duo_twin import (
    anchor, direct, fixtures, header, prepare, replay, twin_starts,
)


class TwinTests(TestCase):
    def check_gate(self, data, row, t, backend="auto"):
        a, b, c, d = map(int, data)
        for inhibit in (False, True):
            r = replay(row, t, inhibit=inhibit, backend=backend)
            early = a & b & int(not inhibit)
            late = c & d
            self.assertEqual(r.data, data)
            self.assertEqual(r.nand, 1-(a & b))
            self.assertEqual(r.contacts, f"{early}{early | late}")
            date = t+2*anchor(t)
            self.assertEqual(r.missed, date+14 if early else date+36 if late else None)
            self.assertEqual(r.missed, r.double_zero)

    def test_compact(self):
        for bits in product((0, 1), repeat=4):
            for tail in ("0", "1", "1101001"):
                self.check_gate("".join(map(str, bits)), direct(*bits, tail=tail), 0)

    def test_four_physical_samples(self):
        cases = fixtures()
        self.assertEqual(sorted(cases), [f"{j:04b}" for j in range(16)])
        for data, z in cases.items():
            self.check_gate(data, prepare(z), 4)

    def test_edited(self):
        self.check_gate("1111", prepare(0x114514515), 4, "python")
        self.check_gate("1101", prepare(0x451451450), 4, "python")

    def test_padded(self):
        self.assertEqual(twin_starts("001", "0"*11), list(range(1028, 1500, 88)))
        self.assertEqual(twin_starts("001", "0"*10+"1"), [])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            header(1, 1, 2, 0)
        with self.assertRaises(ValueError):
            prepare(5, 2)
        with self.assertRaises(ValueError):
            replay(prepare(127), 4)
