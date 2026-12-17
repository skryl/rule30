import re
import unittest
from itertools import product
from pathlib import Path

from research.transit.fetch import transit_fetch as tf
from research.general.orbits.orbits import EXE


class Fetch(unittest.TestCase):
    def test_words(self):
        root = Path(__file__).resolve().parents[1]
        text = (root / "Rule30" / "TransitFetchTable.lean").read_text()
        self.assertEqual(tuple(int(x, 16) for x in re.findall(r"0x[0-9A-F]+", text)), tf.CODES)
        self.assertEqual(len(set(tf.CODES)), 256)
        self.assertTrue(all(x.bit_length() <= 44 for x in tf.CODES))

    def test_preparation(self):
        values = [int(i*i % 13 < 6) for i in range(301)]
        raw = tf.pack(values)
        self.assertEqual(len(raw), len(values))
        x = int(raw[::-1], 2)
        t = 0
        for i, v in enumerate(values):
            if i//2 > t:
                x ^= (x >> 1) | (x >> 2)
                t += 1
            self.assertEqual((x >> (len(raw)-1-i)) & 1, v)
        for d, p, q in product(range(2), repeat=3):
            self.assertTrue(tf.layout([(d, p, q)], [], []).endswith(f"{d}{p}{q}0"))

    def test_compact(self):
        for case in product(range(2), repeat=5):
            self.assertEqual(tf.compact(*case, backend="python"), "python")
        if EXE.is_file():
            self.assertEqual(tf.compact(0, 0, 0, 1, 1, repeats=1, backend="scalar"), "scalar")

    def test_actual_words(self):
        low = list(range(16))
        high = list(reversed(low))
        for flag in (0, 1):
            _, b, out = tf.replay([], low, high, flag, tail="101100")
            self.assertEqual(b, flag)
            self.assertEqual(out, [tf.image(z) for z in (high if b else low)])

    def test_compare_and_flag_edit(self):
        for i in range(10):
            checks = [(0, j % 2, (j % 2) ^ int(i == j)) for j in range(9)]
            for enable, edit in product(range(2), repeat=2):
                b = (enable & int(i == 9)) ^ edit
                _, flag, out = tf.replay(checks, [0, 6], [8, 14], enable, edit=edit)
                self.assertEqual(flag, b)
                self.assertEqual(out, [9, 15] if b else [0, 6])

    def test_independent_steps(self):
        for d, p, q, b in product(range(2), repeat=4):
            _, flag, out = tf.replay([(d, p, q)], [2], [15], b, tail="111")
            self.assertEqual(flag, d ^ (b & (p == q)))
            self.assertEqual(out, [14 if flag else 2])

    def test_python_reference(self):
        checks = [(0, 0, 1), (1, 1, 0), (1, 0, 0)]
        for edit in (False, True):
            a = tf.replay(checks, [1, 6], [9, 14], 1, edit=edit, backend="python")
            b = tf.replay(checks, [1, 6], [9, 14], 1, edit=edit)
            self.assertEqual(a[1:], b[1:])

    def test_rejected_inputs(self):
        with self.assertRaises(ValueError):
            tf.layout([(1, 0, 2)], [], [])
        with self.assertRaises(ValueError):
            tf.instructions([0], [])
        with self.assertRaises(ValueError):
            tf.instructions([16], [0])
        with self.assertRaises(ValueError):
            tf.replay([], [1], [0], -1)


if __name__ == "__main__":
    unittest.main()
