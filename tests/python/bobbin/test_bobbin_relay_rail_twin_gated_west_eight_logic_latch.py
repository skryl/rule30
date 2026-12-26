"""Autonomous nonlinear feedback on the 16-turn WestEight latch."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic_latch as latch


class LatchTests(unittest.TestCase):
    def test_closure(self):
        self.assertEqual(latch.certificates(), (34, 31, 20, 59))
        a, b, c = latch.register()
        self.assertFalse((a & b) | (a & c) | (b & c))

    def test_scripts(self):
        for ds in product(range(2), repeat=3):
            x = 1
            expected = [x]
            for d in ds:
                x = 1-(x | d)
                expected.append(x)
            self.assertEqual(latch.script(1, 1, ds, 91, "python")[1], expected)

    def test_signs(self):
        self.assertEqual(latch.start(0, 1) ^ latch.start(0, 0), 1 << 20)
        self.assertEqual(latch.start(1, 0) ^ latch.start(0, 0), 0x9a8)
        for x, d in product(range(2), repeat=2):
            self.assertEqual(latch.direct(x, d, 199, "python")[1], (1-x) & d)

    def test_projection(self):
        w = latch.inputs(0, 0, 0, 0, 7)
        for data in product(range(2), repeat=4):
            word = latch.inputs(*data, 7)
            self.assertEqual(word ^ w, sum(d << i for i, d in zip((2, 4, 17, 32), data)))
            self.assertEqual(tuple(latch.bit(word, i) for i in (2, 4, 17, 32)), data)

    def test_chain(self):
        for u, v, d, e in product(range(2), repeat=4):
            x = u & v
            y = (1-x) & d
            z = (1-y) & e
            self.assertEqual(latch.chain(u, v, d, e, 37, "python")[1], (x, y, z))

    def test_distant(self):
        self.assertEqual(latch.distant("python")[1], (
            [(0, 1, 0), (1, 0, 1)], [(0, 0, 0), (0, 0, 1)]))

    def test_distant_pair(self):
        self.assertEqual(latch.distant_pair("python")[1], (0, 0, 1, 0))

    def test_self_driven(self):
        _, w = latch.logic.replay(latch.CYCLE, 41918, 16*5, "python")
        self.assertEqual(latch.triples(w), [
            (1, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 0), (0, 0, 1)])
        self.assertEqual(w[-1].bit_length(), 16+144*5)


if __name__ == "__main__":
    unittest.main()
