from unittest import TestCase, skipUnless

from research.bobbin.relay.bobbin_relay_rail_twin_quartet_weight import (
    SPAN, connected, direct, observe, readings, record,
)
from research.general.orbits.orbits import EXE


def expected(count, parity, word):
    samples = [(count, "AB"[parity])]
    for bit in word:
        parity ^= int(bit)
        count += parity
        samples.append((count, "AB"[parity]))
    return samples


class WeightTest(TestCase):
    def test_projection(self):
        lo, hi = [int(record(b), 2) for b in "01"]
        self.assertEqual(hi ^ lo, (1 << 222) | (1 << 225))
        self.assertEqual(hi | lo, hi)
        for j in range(3):
            a, b = [direct(0, "1"*j+x+"11") for x in "01"]
            changes = {a.row.start+i for i, (u, v) in
                       enumerate(zip(a.row.data, b.row.data, strict=True)) if u != v}
            self.assertEqual(changes, set(a.pins(j)))
        a, b = [direct(x, "0101") for x in (0, 1)]
        self.assertEqual(a.row.data[:-3], b.row.data[:-3])
        self.assertEqual((a.row.data[-3:], b.row.data[-3:]), ("000", "100"))

    @skipUnless(EXE.is_file(), "build orbit_fast to replay the clocked records")
    def test_parity(self):
        for x in (0, 1):
            w = direct(x, "100110", "1")
            self.assertEqual(len(w.row.left), SPAN)
            self.assertEqual(observe(w, 10)[1], expected(0, x, "1001101111"))

    @skipUnless(EXE.is_file(), "build orbit_fast to replay the clocked records")
    def test_connected(self):
        for b in (0, 1):
            w = connected("110", b, "APAA", 0x10, "010", "10")
            self.assertEqual(w.bound, 19)
            self.assertEqual(len(w.row.left), 2*SPAN)
            self.assertEqual(observe(w, 7)[1], expected(19*b, b, "0101010"))

    @skipUnless(EXE.is_file(), "build orbit_fast to sample the literal cells")
    def test_cells(self):
        for x in range(2):
            w = connected("110", x, "APAA", 0x10, "0110", "1")
            expected_bits = [(i, int(label == "B")) for i, label in expected(19*x, x, "01101111")]
            self.assertEqual(readings(w, 8)[1], expected_bits)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            direct(0, "", "")
        with self.assertRaises(ValueError):
            record("2")
        with self.assertRaises(ValueError):
            observe(direct(0, ""), -1)
