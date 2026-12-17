import unittest

from research.general.packets.relay import evolve, packed
from research.general.sweep.sweep import Strip, replay


def direct(t, j, count, active=True):
    """Full dependency interval, without right-side periodic reduction."""
    seed = packed("".join(str(int((i % 4 != 3) ^ (active and i == 0))) for i in range(j, j + 2*t + count)))
    return format(evolve(seed, t) & ((1 << count) - 1), f"0{count}b")[::-1]


class SweepTest(unittest.TestCase):
    def test_strip(self):
        strip = Strip(52)
        for active in (False, True):
            for t in [0, 1, 2, 3, 4, 8, 12, 19, 37, 126, 387]:
                row = strip.advance(strip.initial(active), 0, t)
                self.assertEqual(strip.sample(row, -52, 57), direct(t, -52, 57, active))

    def test_first_scans(self):
        rows = list(replay(15))
        self.assertEqual([r.distance for r in rows], [4,6,8,10,11,13,15,20,23,24,26,28,32,34,35,37])
        self.assertEqual([r.n for r in rows if r.digit == 0], [1,9])
        self.assertEqual(rows[-1].lane, -19)

    def test_active_crossing(self):
        sample = list(replay(9))[-1]
        self.assertEqual((sample.source, sample.stop), (4104, 4108))
        self.assertEqual(direct(4100, -24, 11), "00111011101")
        self.assertEqual(direct(4104, -24, 5), "01101")
        self.assertEqual(direct(4108, -24, 11), sample.incoming)
        self.assertEqual((sample.incoming, sample.output), ("00111001100", "11101"))
        self.assertEqual((sample.corrected, sample.corrected_output), ("10111001100", "01101"))
        original = packed(direct(4104, -24, 21))
        self.assertEqual(evolve(original, 8) & 31, packed("11101"))
        self.assertEqual(evolve(original ^ 1, 8) & 31, packed("01101"))

    def test_detect_short_strip(self):
        with self.assertRaises(ValueError):
            list(replay(10, width=12))


if __name__ == "__main__":
    unittest.main()
