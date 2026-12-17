import unittest
from collections import Counter
from itertools import product
from pathlib import Path

from research.double_relay_bobbin_track.post_foldback.double_relay_bobbin_track_post_foldback import Tail
from research.double_relay_bobbin_track.post_foldback_third.double_relay_bobbin_track_post_foldback_third import (
    components, graph, history, labels, limit, verify,
)


class ThirdTests(unittest.TestCase):
    def test_table(self):
        data = labels()
        self.assertEqual(len(data), 432)
        self.assertEqual(verify(data), 517)
        file = (Path(__file__).resolve().parents[1] / "Rule30" /
                "DoubleRelayBobbinTrackPostFoldbackThirdLabel.lean")
        numeral = file.read_text().split("def labels : Nat :=", 1)[1].split()[0]
        self.assertEqual(int(numeral), int.from_bytes(data, byteorder="little"))

    def test_components(self):
        g = graph()
        _, groups = components(g)
        count = Counter(map(len, groups))
        self.assertEqual(count, {1: 419, 4: 1, 9: 1})
        with self.assertRaises(AssertionError):
            verify(bytes(len(g)))
        with self.assertRaises(ValueError):
            verify(labels()[:-1])

    def test_aligned_predecessors(self):
        for w in product("01", repeat=8):
            y = Tail("", "".join(w))
            for pairs in product(range(4), repeat=3):
                x = history(y, pairs)[-1]
                if len(set(w)) > 1:
                    self.assertEqual(16 % len(x.loop), 0)
                    self.assertLessEqual(len(x.prefix), 126)

    def test_alignment(self):
        v = Tail("", "0011")
        self.assertEqual([len(z.loop) for z in history(v, (0, 0, 0))], [4, 8, 8, 16])
        self.assertEqual(limit(v, 3), (128, 16))
        self.assertEqual(limit(Tail("", "0"), 3), (384, 48))
        self.assertEqual(limit(Tail("", "101"), 4), (1152, 96))
        with self.assertRaises(ValueError):
            limit(v, -1)


if __name__ == "__main__":
    unittest.main()
