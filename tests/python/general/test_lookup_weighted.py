from unittest import TestCase

from research.general.lookup import weighted as w


class WeightedTest(TestCase):
    def test_time_count_and_one_pin(self):
        for weights in ((), (0,), (1, 3), (2, 0, 4), (1, 2, 4, 8)):
            layout = w.launch(weights)
            base = layout.row(0)
            offsets = [-(363+534*j+152*sum(weights[:j])) for j in range(len(weights))]
            self.assertEqual(tuple(offsets), layout.pins)
            self.assertEqual((layout.ticks, layout.cut), (
                484+360*len(weights)+96*sum(weights), 754+534*len(weights)+152*sum(weights)))
            for x in range(1 << len(weights)):
                other = layout.row(x)
                diff = {j+base.start for j, (a, b) in enumerate(zip(base.data, other.data)) if a != b}
                self.assertEqual(diff, {p for j, p in enumerate(offsets) if x >> j & 1})
                self.assertEqual(layout.check(x)[1], sum(t for j, t in enumerate(weights) if x >> j & 1))

    def test_three_bit_geometries(self):
        base = w.binary(3, payload=w.load(0))
        self.assertEqual((base.ticks, base.cut, base.pins), (2236, 3420, (-363, -1049, -1887)))
        self.assertEqual(len(base.template), 4214)
        for table in range(256):
            other = w.binary(3, payload=w.load(table))
            self.assertEqual(base.template[340:], other.template[340:])
        for j in (0, 1, 5, 7):
            self.assertEqual(base.check(j)[1], j)

    def test_fixed_tap(self):
        for mask in (0, 1, 0x96, 0xE8, 0xFF):
            for i in range(8):
                self.assertEqual(w.read(mask, i)[1], mask >> i & 1)
        self.assertEqual(w.read(0x96, 4, "python")[1], 1)

    def test_general_receiver(self):
        for s in ("0"*16, "110101101001001", "11100011001000101"*4):
            circuit = w.launch((1, 0, 2), s)
            for i in (0, 1, 2, 4, 7):
                circuit.check(i)

    def test_four_bit_parity(self):
        for i in range(16):
            self.assertEqual(w.read_wide(57783200, i)[1], i.bit_count() % 2)

    def test_bad_arguments(self):
        for value in (-1, 8):
            with self.assertRaises(ValueError):
                w.binary(3).row(value)
        for weights in ((-1,), (1.5,)):
            with self.assertRaises(ValueError):
                w.launch(weights)
        for payload in ("10x", "1112"):
            with self.assertRaises(ValueError):
                w.launch((), payload)
