from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.deadline.watch_deadline import BASE, DEPTH, LIMIT, decide, rank, value
from research.watch.unary.watch_unary import load, pack
from research.general.watched.watched import WALL, cone


def direct(raw, ticks):
    data = f"{raw:b}"[::-1]
    left = "".join(WALL[-i % 7] for i in range(7))
    seed = Row(data, 1, left, "0")
    _, samples = sample(seed, [(t, 0, 2) for t in range(ticks + 1)])
    return samples.index("01") if "01" in samples else None


class Deadline(TestCase):
    def test_ordinary_cones(self):
        for w in range(2048):
            result = decide(w << 1)
            first = next((t for t, (pair, _) in enumerate(cone(w, 384)) if pair == 2), None)
            self.assertEqual(first, result.first)
            self.assertLess(result.checked_through, LIMIT)
        self.assertEqual(decide(0x71A09 << 1).first, 240)
        self.assertEqual(decide(0x88AA2 << 1).first, 108)
        silent = decide(0x882A2 << 1)
        self.assertIsNone(silent.first)
        self.assertEqual(silent.checked_through, 68)

    def test_thirteen_depths(self):
        payload = 0xF4AB6C27B06EEE27
        expected = [0, 32, 76, 128, 180, 232, 284, 336, 388, 440, 492, 536, 580]
        for d, t in enumerate(expected + [None, None]):
            raw = pack(d, payload)
            self.assertEqual(decide(raw).first, t)
            self.assertEqual(direct(raw, 1024), t)

    def test_signed_changes(self):
        for d, t in enumerate([4, 92, 264, 308, None]):
            self.assertEqual(decide(pack(d, 517720)).first, t)
        for g, h, a, b in product(range(16), range(16), range(2), range(2)):
            raw = load(g, h, a, b, 0xB709)
            match = (g >> (a + 2 * b)) & 1
            self.assertEqual(decide(raw).first is not None, bool(match))
            self.assertIsNone(decide(pack(1, raw)).first)

    def test_padding_and_rejection(self):
        self.assertRaises(ValueError, decide, -1)
        for word in [0, 1, 3, 11, 0xF4AB6C27B06EEE27, (1 << 2500) - 1]:
            self.assertEqual(rank(word), rank(word % 2**43))
            # The last rank in the score still reads up to 43 bits.
            same = [value(pack(d, word)) for d in (DEPTH + 6, DEPTH + 40)]
            self.assertEqual(same[0], same[1])
            self.assertLess(same[0], BASE**DEPTH)
            self.assertIsNone(decide(pack(DEPTH, word)).first)
