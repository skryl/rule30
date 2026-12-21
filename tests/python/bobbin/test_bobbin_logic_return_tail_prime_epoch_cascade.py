import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_cascade as gates


class CascadeTest(unittest.TestCase):
    def test_layout(self):
        words = gates.programs()
        self.assertEqual(len(set(words)), 4096)
        x = gates.row(8, 240, 0, 0)
        self.assertEqual((x.start, x.right, x.left), (-44, gates.WIND, "0"))
        for ab, yz in product(range(4), repeat=2):
            y = gates.row(8, 240, ab, yz)
            self.assertEqual(int(y.data, 2) ^ int(x.data, 2), ab << 14 | yz << 43)

    def test_generated_product(self):
        # f is AND, g copies the new Y. Flipping initial Y changes
        # both outputs, flipping Z changes only Z.
        for ab, yz in product(range(4), repeat=2):
            _, out = gates.replay(8, 240, ab, yz, extra=271)
            y = (yz & 1) ^ (ab == 3)
            self.assertEqual(out, y | ((yz >> 1) ^ y) << 1)

    def test_incremented_address(self):
        # g reads the high address bit after the increment.
        for ab in range(4):
            _, out = gates.replay(0, 0xCC, ab, 0)
            self.assertEqual(out, (ab+1) & 2)

    def test_python(self):
        for f, g in ((3, 91), (15, 255), (0, 0)):
            engine, out = gates.replay(f, g, 1, 2, backend="python")
            self.assertEqual(engine, "python")
            self.assertEqual(out, gates.replay(f, g, 1, 2)[1])

    def test_bounds(self):
        for args in ((16, 0, 0, 0), (0, 256, 0, 0), (0, 0, -1, 0), (0, 0, 0, 4)):
            with self.assertRaises(ValueError):
                gates.row(*args)
