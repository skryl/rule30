import random
import unittest
from itertools import product

from research.quick_library.pulse import quick_library_pulse as p


class StationaryPulse(unittest.TestCase):
    def test_all_local_extensions(self):
        p.validate()

    def test_every_command_pair(self):
        rng = random.Random(681)
        for a, b in product(p.CODES, repeat=2):
            p.replay([a, b], rng.getrandbits(100), 6)

    def test_random_script(self):
        rng = random.Random(682)
        sequence = rng.choices(list(p.CODES), k=110)
        p.replay(sequence, rng.getrandbits(150), 110)

    def test_independent_address(self):
        for address, old, new in product((0, 1), repeat=3):
            script = [f"load0{new}", "hold", "check"]
            for upper in (0, 0x123456789AB):
                w = p.selector_input(address, old, upper)
                a = p.advance(script[0], w)
                self.assertEqual((a & 1, (a >> 1) & 1, (a >> 3) & 1, (a >> 6) & 1),
                                 (0, new, old, address))
                selected = new if address else old
                self.assertEqual(p.replay(script, w, 2)[1], [22] if selected else [])

    def test_controlled_write(self):
        rng = random.Random(683)
        for _ in range(100):
            w = rng.getrandbits(91)
            x, y = p.advance("hold", w), p.advance("check", w)
            self.assertEqual(x ^ y, 1)
            a, b = p.advance("check", x), p.advance("check", y)
            self.assertEqual((a ^ b) >> 11, 1)
            self.assertEqual(a.bit_length(), w.bit_length()+22)

    def test_repeating_selector(self):
        samples = {(0, 0, 0): 14, (0, 0, 1): 4, (0, 1, 0): 0, (0, 1, 1): 260,
                   (1, 0, 0): 7, (1, 0, 1): 132, (1, 1, 0): 38, (1, 1, 1): 494}
        for (u, v, address), w in samples.items():
            s = p.advance("set0", w)
            self.assertEqual((s >> 1) & 1, address)
            self.assertEqual([p.sense(((s >> 2) << 1) | bit) for bit in (0, 1)], [u, v])
            self.assertEqual(p.replay(["set0", "hold", "check"], w, 2)[1],
                             [22] if (v if address else u) else [])

    def test_periodic_and_truncated(self):
        script = ["hold", "check"]
        x, y = [p.periodic_row(script, w) for w in (0, 0xAF431)]
        self.assertEqual((-x.start, len(x.left)), (1570, 13123))
        self.assertEqual((x.left, x.start, x.right), (y.left, y.start, y.right))
        a = p.replay(script, 0xAF431, 180, periodic=True)
        b = p.replay(script, 0xAF431, 180)
        self.assertEqual(a, b)

    def test_persistent_hold(self):
        self.assertEqual(p.replay(["hold"], 1, 30, periodic=True)[1], [])

    def test_arguments(self):
        with self.assertRaises(ValueError):
            p.advance("invalid", 0)
        with self.assertRaises(ValueError):
            p.periodic_row([], 0)
        with self.assertRaises(ValueError):
            p.periodic_row(["check"], 2, limit=1)
        with self.assertRaises(ValueError):
            p.selector_input(2, 0)
        with self.assertRaises(ValueError):
            p.replay(["set1"], -1, 1)


if __name__ == "__main__":
    unittest.main()
