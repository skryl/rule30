import unittest
from itertools import product

from research.watch_head_canal.twin_gate.watch_head_canal_twin_gate import INPUTS, PAIRS, date, install, replay


class CanalTwinGateTests(unittest.TestCase):
    def test_raw_inputs(self):
        base = install("000")
        self.assertEqual((base.start, len(base.data)), (-163, 199))
        for single, expected in (("100", 35), ("010", 31), ("001", 25)):
            other = install(single)
            self.assertEqual([i+base.start for i, (a, b) in
                              enumerate(zip(base.data, other.data)) if a != b], [expected])

    def test_table(self):
        for uvw, expected in zip(INPUTS, (71, 71, 84, None, 84, 84, 71, None)):
            r = replay(uvw, right="101001")
            self.assertEqual(r.flips, ())
            self.assertEqual(r.alarm, expected)
            if expected is None:
                self.assertEqual(r.tapes[8:14], ("1", "01", "1", "1", "01", "1"))
            else:
                self.assertEqual(r.tapes[-4:], ("01", "1", "0", ""))
                self.assertEqual(date(len(r.tapes)-1), expected)

    def test_reassignment(self):
        for uvw, pair in product(INPUTS, PAIRS):
            r = replay(uvw, set_pair=pair, right="10001011", through=128)
            self.assertEqual(r.actual, pair)
            self.assertEqual(r.alarm, {"00": 71, "10": 84, "01": None, "11": None}[pair])
            self.assertEqual(r.flips, tuple((17, j) for j, a, b in
                                            zip((26, 22), r.natural, pair) if a != b))

    def test_silence_and_delay(self):
        a = replay("110", through=512)
        b = replay("010", through=512)
        c = replay("011", through=512)
        d = replay("111", through=512)
        self.assertEqual(a.trace[:71], c.trace[:71])
        self.assertEqual(b.trace[:84], c.trace[:84])
        self.assertEqual(b.alarm-a.alarm, 13)
        self.assertEqual(c.trace, d.trace)
        self.assertNotEqual(a.trace[71], b.trace[71])
        self.assertNotEqual(b.trace[84], c.trace[84])

    def test_scalar(self):
        for uvw, target in (("000", None), ("010", "01"), ("111", "10")):
            a = replay(uvw, set_pair=target, right="0011", through=96)
            b = replay(uvw, set_pair=target, right="0011", through=96, backend="python")
            self.assertEqual((a.tapes, a.trace, a.flips), (b.tapes, b.trace, b.flips))

    def test_validation(self):
        for params in ({"uvw": "11"}, {"through": 83}, {"set_pair": "012"}):
            with self.assertRaises(ValueError):
                replay(**params)


if __name__ == "__main__":
    unittest.main()
