"""Check the local edge tracker, detector and conditional physical return."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_head as head
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity as single


def next_bits(word):
    x = list(map(int, "1"+word))
    return "".join(str(a ^ (b | c)) for a, b, c in zip(x, x[1:], x[2:]))


class HeadTests(unittest.TestCase):
    def test_move(self):
        # The first 01 pair is incomplete, with a high immediately west.
        seen = set()
        for value in range(128):
            word = f"{value:07b}"
            if word.startswith("01"):
                continue
            y = next_bits(word)
            pos = 0
            while y.startswith("01", pos):
                pos += 2
            seen.add(pos)
            self.assertEqual(head.move(word), pos)
        self.assertEqual(seen, {0, 2, 4})

    def test_full_alphabet(self):
        totals = {}
        for value in range(1 << 14):
            word = f"{value:014b}"
            hit = head.read(word)
            if hit is None:
                continue
            totals[hit] = totals.get(hit, 0)+1
            p, c = hit
            d = 0 if p else 3 if c else 5
            for _ in range(d):
                self.assertFalse(word.startswith(("0010", "01")))
                word = next_bits(word)
            self.assertTrue(word.startswith("0010"))
            self.assertTrue(next_bits(next_bits(word)).startswith("0000"))
        self.assertEqual(totals, {(0, 0): 128, (0, 1): 128, (1, 0): 1, (1, 1): 1})

    def test_initial(self):
        for c in range(2):
            row = single.initial(c, ())
            _, hit = head.replay(row, -65, 32, backend="python")
            self.assertEqual((hit.tick, hit.site, hit.parity, hit.marker), (32, -29, 0, c))

    def test_position_independent(self):
        for z in (-30000, 49):
            frames = [(z, "10001001010111"), (z+4, "00100010001011")]
            self.assertEqual(head.packet(frames, z), (1, z+4, 1, 0, "1011"))
            self.assertIsNone(head.packet(frames[:1], z))

    def test_programs(self):
        hits = [hit for _, hit in head.programs()]
        self.assertEqual(len(hits), 16)
        self.assertEqual({h.delay for h in hits}, {0, 3, 5})
        self.assertEqual({h.tick for h in hits}, {5522, 5537, 8282, 8297})

    def test_registers(self):
        hits = [hit for _, hit in head.registers()]
        self.assertEqual([(h.tick, h.site, h.gates, h.delay) for h in hits], [
            (10496, 9549, "0100", 5), (10496, 9549, "1011", 3)])


if __name__ == "__main__":
    unittest.main()
