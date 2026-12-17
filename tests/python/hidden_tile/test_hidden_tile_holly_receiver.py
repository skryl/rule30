import unittest
from pathlib import Path

from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import DELAY, FACE, MESSAGE, clock
from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import check, qualify


class ReceiverTests(unittest.TestCase):
    def test_chart(self):
        hit = check(FACE, 585, 449, DELAY)
        self.assertEqual(hit.messages, MESSAGE)
        self.assertEqual(hit.widths, (46, 62, 115, 45, 110, 131, 110, 44, 97))
        self.assertEqual(hit.clock, sum(v << (2*i) for i, v in enumerate(clock())))
        file = Path(__file__).resolve().parents[3] / "Rule30" / "HiddenTileHollyNineChart.lean"
        cut = file.read_text().split("def routeBits", 1)[1]
        entries = cut.split(":= [", 1)[1].split("][i.val]", 1)[0]
        self.assertEqual(hit.routes, tuple(int(x, 16) for x in entries.split(",")))

    def test_limits(self):
        self.assertIsNone(check(FACE, 585, 450, DELAY))
        self.assertIsNone(check(FACE ^ (1 << 584), 585, 449, DELAY))
        self.assertIsNone(check(FACE, 585, 89, DELAY))
        self.assertIsNone(check(FACE, 585, 449, DELAY, bits=45))
        self.assertIsNone(check(FACE, 585, 449, DELAY, distinct=3))
        with self.assertRaises(ValueError):
            check(FACE, 585, 449, (1, 1))

    def test_stream(self):
        line = f"585 449 453 480 28 {hex(FACE)}"
        result = list(qualify([line, line], DELAY, back=0))
        self.assertEqual(len(result), 1)
        self.assertEqual(result[0][:3], (585, 449, FACE))
        self.assertEqual(result[0][3].messages, MESSAGE)


if __name__ == "__main__":
    unittest.main()
