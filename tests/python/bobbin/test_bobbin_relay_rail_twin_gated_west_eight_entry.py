"""Half adder across arbitrary blank space."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_entry as entry


class WestEntryTests(unittest.TestCase):
    def test_reject(self):
        for args in ((0, 1, 1, 0), (1, 1, 2, 0)):
            with self.assertRaises(ValueError):
                entry.launch(*args)
        with self.assertRaises(ValueError):
            entry.launch(1, 1, 1, 0, w=-1)
        with self.assertRaises(ValueError):
            entry.replay(1, 1, 1, 0, later=-1)

    def test_scalar_inverse(self):
        for drive in ("021", "323123301", "0011320010022"):
            goal = "10010010011010111"
            data = entry.scalar(drive, goal)
            for c in drive:
                bits = list(map(int, data))+[int(c) & 1, int(c) >> 1]
                data = "".join(str(a ^ (b | d)) for a, b, d in zip(bits, bits[1:], bits[2:]))
            self.assertEqual(goal, data)

    def test_placement(self):
        n = 4
        a, b = (entry.launch(n, 1, v, 0, backend="python") for v in (0, 1))
        self.assertEqual(a.left, b.left)
        self.assertEqual((a[-9*n], a[-9*n+1]), (1, 0))
        self.assertEqual([i for i in range(a.start, 7*n+20) if a[i] != b[i]], [7*n])
        self.assertTrue(all(a[i] == 0 for i in range(-9*n+2, 7*n)))
        self.assertTrue(all(a[i] == int(entry.cmd.west.PERIOD[(-6-i) % 65])
                            for i in range(a.start-65, -6-545*n+1)))

    def test_readout(self):
        for n in (1, 3, 9):
            for u, v, z in product(range(2), repeat=3):
                _, pins, value = entry.replay(n, u, v, z, w=69, backend="python", later=3)
                self.assertEqual(value, (u ^ v) if z else (u & v))
                self.assertEqual(pins >> 4, 1-v)

    def test_trailing_register(self):
        for u, v, z in product(range(2), repeat=3):
            self.assertEqual(len({entry.record(4, u, v, z, i) for i in range(32)}), 32)
        entry.replay(3, 1, 0, 1, (8, 5, 6, 3), 7, "python", 2)

    @unittest.skipUnless(entry.PRELOAD.is_file(), "make preload_fast")
    def test_same_patch(self):
        for args in ((3, 1, 0, ()), (4, 0, 1, (4, 2))):
            self.assertEqual(entry.western(*args, "auto"), entry.western(*args, "python"))


if __name__ == "__main__":
    unittest.main()
