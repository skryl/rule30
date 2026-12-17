from pathlib import Path
import unittest

from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import LIVE, SENT, pulse, replay


class SixteenTests(unittest.TestCase):
    def test_pulses(self):
        source = Path(__file__).resolve().parents[3] / "Rule30" / "HiddenTileHollySixteenClimb.lean"
        data = source.read_text().split("def pulse", 1)[1]
        values = data.split(":= [", 1)[1].split("][i.val]", 1)[0]
        self.assertEqual(tuple(int(v, 16) for v in values.split(",")),
                         tuple(int(pulse(i)[::-1], 2) for i in range(16)))

    def test_all_phases(self):
        self.assertEqual(set(LIVE), set(range(16)))
        self.assertEqual(set(SENT), set(range(16)))
        for i in range(16):
            with self.subTest(i=i):
                _, reads, out = replay(i, 17, right="10011")
                self.assertEqual(reads, tuple(LIVE[(i+k) % 16] for k in range(17)))
                self.assertEqual(out, SENT[(i+1) % 16])

    def test_immediate(self):
        self.assertEqual(replay(7, 0, future="", right="1")[1:], ((), SENT[7]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(16)
        with self.assertRaises(ValueError):
            replay(3, -1)
        with self.assertRaises(ValueError):
            replay(4, future="11x")


if __name__ == "__main__":
    unittest.main()
