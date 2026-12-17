import random
import unittest
from itertools import product

from research.quick_library.pulse_loop import quick_library_pulse_loop as loop


class StationaryControl(unittest.TestCase):
    def test_every_prefix_extension(self):
        loop.validate()

    def test_all_command_pairs(self):
        rng = random.Random(521)
        for pair in product(loop.CODES, repeat=2):
            for bit in (0, 1):
                loop.replay(pair, loop.load(bit, rng.getrandbits(70)), 4)

    def test_reset_keeps_memory(self):
        rng = random.Random(522)
        for bit in (0, 1):
            for _ in range(25):
                word = loop.load(bit, rng.getrandbits(300))
                x, y = [loop.advance(op, word) for op in ("set0", "set1")]
                self.assertEqual((loop.register(x), loop.register(y)), (0, 1))
                self.assertEqual(x >> 9, y >> 9)
                self.assertEqual(x.bit_length(), word.bit_length()+52)

    def test_all_addresses(self):
        for a, l, r in product((0, 1), repeat=3):
            for rest in (0, 0x323AEEEEFC):
                w = loop.selector(a, l, r, rest)
                self.assertEqual((w >> 13 & 1, w >> 14 & 1, w >> 16 & 1), (a, l, r))
                value = r if a else l
                self.assertEqual(loop.sense(w), value)
                _, hits = loop.replay(["probe"], w, 1)
                self.assertEqual(hits, [52] if value else [])

    def test_gate(self):
        for a, d in product((0, 1), repeat=2):
            _, hits = loop.gate(a, d)
            self.assertEqual(hits[0], 5720 if a else 5772 if d else 14404)
            self.assertEqual(5720 in hits, bool(a))
            self.assertEqual(5772 in hits, (not a) and d)

    def test_gate_inputs_are_literal(self):
        rows = {(a, d): loop.window(["probe"], loop.distant(a, d), 7)
                for a, d in product((0, 1), repeat=2)}
        for (a, d), row in rows.items():
            self.assertEqual((row[554], row[1791]), (a, d))
            self.assertEqual([j for j in range(-470, 1810) if row[j] != rows[0, 0][j]],
                             [554]*a+[1791]*d)

    def test_positive_suppresses_high(self):
        rng = random.Random(523)
        seen = 0
        for _ in range(25):
            w = loop.load(0, rng.getrandbits(130))
            for _ in range(14):
                w = loop.advance("probe", w)
                if loop.register(w):
                    seen += 1
                    self.assertEqual(loop.sense(w), 1)
                    self.assertEqual(loop.register(loop.advance("probe", w)), 0)
        self.assertGreater(seen, 0)

    def test_same_infinite_tape(self):
        script = ["probe", "set1", "hold"]
        short = loop.window(script, loop.load(1, 43), 4)
        long = loop.window(script, loop.load(0, 124), 31)
        self.assertEqual([short[i] for i in range(short.start, 0)],
                         [long[i] for i in range(short.start, 0)])
        self.assertEqual(loop.replay(script, loop.load(1, 43), 8, backend="python")[1],
                         [0, 156, 312])

    def test_arguments(self):
        for w in (-1, 0, 7, 0x3FF):
            with self.assertRaises(ValueError):
                loop.register(w)
        with self.assertRaises(ValueError):
            loop.replay(["ignored"], loop.load(1, 0), 1)
        with self.assertRaises(ValueError):
            loop.replay([], loop.load(0, 0), 3)
        with self.assertRaises(ValueError):
            loop.distant(2, 0)


if __name__ == "__main__":
    unittest.main()
