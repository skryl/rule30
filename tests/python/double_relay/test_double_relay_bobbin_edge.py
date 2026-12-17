"""Check the finite reader independently against literal tag commands."""
import unittest

from research.double_relay.bobbin_eight.double_relay_bobbin_eight import choose, replay
from research.double_relay.bobbin_edge.double_relay_bobbin_edge import Reader, Record, heads, observe


class Edge(unittest.TestCase):
    def test_exact(self):
        for seed in range(1, 34):
            events = list(replay(seed, 5))
            expected = [Record(e.reached+8*e.result+1, int(e.bit), int(e.bit))
                        for e in events]
            bits = list(heads(seed, expected[-1].command+2))
            self.assertEqual(list(observe(bits)), expected)
            for e, rec in zip(events, expected, strict=True):
                self.assertEqual(rec.sent, bits[e.pin])
                self.assertEqual(rec.returned, bits[e.read_at])
                self.assertEqual(rec.command-e.read_at, 17 if rec.sent else 1)

    def test_prefix(self):
        word = "10101"
        seed = choose(word)
        records = list(observe(heads(seed, 7000)))
        self.assertEqual("".join(str(x.sent) for x in records), word)
        self.assertEqual("".join(str(x.returned) for x in records), word)
        self.assertEqual([e.command for e in records], [705, 1465, 2609, 4329, 6913])

    def test_window(self):
        for value in range(1 << 18):
            bits = f"{value:018b}"
            reader = Reader(value >> 1, 1)
            answer = reader.push(value & 1)
            self.assertEqual(reader.window, value)
            if bits.endswith("1000000001"):
                self.assertEqual(answer, (1, int(bits[0])))
                self.assertIsNone(reader.saved)
            else:
                self.assertIsNone(answer)
                if bits[-1] == "1" and "1" in bits[-3:-1]:
                    self.assertEqual(reader.saved, int(bits[-3]))
                else:
                    self.assertEqual(reader.saved, 1)

    def test_silent(self):
        self.assertEqual(list(observe([0]*64)), [])
        self.assertEqual(list(observe([1]*64)), [])
        self.assertEqual(list(observe(map(int, "1"+"000000001"*8))), [])
        self.assertEqual(list(observe(heads(1, 33))), [])
        self.assertEqual(list(observe(heads(1, 34))), [Record(33, 1, 1)])
        self.assertRaises(ValueError, Reader().push, 2)
        self.assertRaises(ValueError, list, heads(0, 8))


if __name__ == "__main__":
    unittest.main()
