import unittest
from itertools import product
from random import Random

from research.double_tape.rhythm.double_tape_rhythm import (ANCHOR, HELPERS, compare, feedback, feeder, gap,
                                mount, observe, table)
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class RhythmTests(unittest.TestCase):
    def test_certificate(self):
        masks, ranks = table()
        self.assertEqual(ranks, 0x30a25924928d30a2512493a2)
        self.assertEqual(
            f"{masks:0256x}",
            "424404462a08280804000440828280020206000608080800090818412080a080"
            "04040404a080a000000004004400040004000404090818080008000822022002"
            "44440444a280a00004000400c48084000206000600080000010818082080a080"
            "020600060808080804000400444544040400044009091849aa88280809081848")

    def test_arbitrary_upper_and_both_output_sites(self):
        rng = Random(143302)
        phases = set()
        for i in range(32):
            a = i-80
            top = Row(f"{i:05b}"[::-1]+f"{rng.getrandbits(256):0256b}",
                      a+9, right="101001111")
            x = mount(top, a)
            self.assertEqual(cone(x, a, a+9), HELPERS)
            self.assertEqual(cone(x, a+9, a+300), cone(top, a+9, a+300))
            readings = observe(x, 96, a=a)
            bits = "".join(str(r.value) for r in readings)
            self.assertNotIn("0000000", bits)
            self.assertNotIn("111", bits)
            for j in (0, 73):
                row, (t, site) = feedback(x, j, a=a)
                self.assertLessEqual(row.index, j+7)
                self.assertEqual(t % 11+site, a+13)
                phases.add(t % 11)
        self.assertEqual(phases, {4, 5})

    def test_signed_counter(self):
        for up, b in product(range(2), range(4)):
            x = feeder(0, b, up)
            u, v = b % 2, b // 2
            expected = (int(u or not v), int(not u and v)) if up else (u & v, 1-u)
            self.assertEqual(tuple(r.value for r in observe(x, 2)), expected)
            windows = [(24, 208, 2), (5911, 6111, 1), (5922, 6106, 2)]
            _, (old, hit, new) = sample(x, windows, "python")
            self.assertEqual((int(old, 2), hit, int(new, 2)),
                             (b, "1", (b+(1 if up else -1)) % 4))

    def test_one_edit_and_high_digits(self):
        x, y = feeder(0, 2), feeder(0, 3)
        self.assertEqual(x.start, ANCHOR)
        self.assertEqual((x.left, x.right), (y.left, y.right))
        self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data))
                          if u != v], [185])
        result = compare(0, 2, 0, 3)
        self.assertEqual(result.rays, (5519, 5518, 5517, 5514))
        self.assertEqual(result.ticks, (11, 8899))
        self.assertEqual(result.inputs, ("110", "010"))
        self.assertEqual(result.outputs, ("0", "1"))
        self.assertEqual(result.edit, (8904, 183))
        for k in range(128):
            odd, distance = gap(k)
            self.assertEqual(distance % 13, 2)
            self.assertEqual(11*distance, (1111 << k)*odd)
            self.assertLessEqual(odd, 25)
            self.assertTrue(odd % 2)


if __name__ == "__main__":
    unittest.main()
