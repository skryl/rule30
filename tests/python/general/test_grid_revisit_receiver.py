"""The pivot and third pulse drive a five-cell receiver."""

import itertools
import unittest

from research.general.grid_revisit import grid_revisit_receiver as receiver


class Receiver(unittest.TestCase):
    def test_raw_pins(self):
        row = receiver.install(0, 0, 1, 0, 0, 0)
        for n, inputs in enumerate(((1, 0, 0), (0, 1, 0), (0, 0, 1))):
            edited = receiver.install(0, 0, 1, *inputs)
            diff = [i for i in range(-549, 44) if edited[i] != row[i]]
            self.assertEqual(diff, [-549+n])
        self.assertEqual((row.left, row.right), ("0", "0"))
        with self.assertRaises(ValueError):
            receiver.install(0, 0, 1, 2, 0, 1)

    def test_all_inputs_and_causal_override(self):
        for a, b, c, h, m, u in itertools.product(range(2), repeat=6):
            args = a, b, c, h, m, u
            _, x = receiver.replay(*args)
            _, y = receiver.replay(*args, flip=True)
            self.assertEqual(x.target != y.target, not m and c)
            self.assertEqual(x.first, y.first)
            self.assertEqual(x.second != y.second, c)

    def test_reference_cone(self):
        _, z = receiver.replay(1, 0, 1, 0, 0, 0, backend="python")
        self.assertEqual(z, receiver.Record(1, 1, 1))


if __name__ == "__main__":
    unittest.main()
