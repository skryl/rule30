import unittest
from itertools import product

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import signals
from research.forward_loom.trio.forward_loom_trio import ANCHOR, LABELS, TICKS, first, transition, trial, visits


class TrioTests(unittest.TestCase):
    def test_register(self):
        self.assertEqual(sorted(LABELS), list(range(9)))
        for i, bit in product(range(9), range(2)):
            self.assertEqual(visits(LABELS[i], bit)[-1], LABELS[transition(i, bit)])

    def test_all_gap_quads(self):
        for start in ("1", "01"):
            for gaps in product(range(7, 14), repeat=4):
                b = start + "".join("0" * (g - 1) + "1" for g in gaps)
                self.assertEqual(first(b), next(signals(b), None))

    def test_literal(self):
        self.assertEqual(trial("00100", "00000"), (170, 171 * TICKS + ANCHOR))
        self.assertEqual(trial("00100", "00100"), (None, None))
        for payload in ("0", "1", "0100", "1110", "1011"):
            for n in range(5):
                for bits in product("01", repeat=n):
                    trial(payload, "".join(bits), 400)

    def test_one_high(self):
        self.assertEqual(LABELS[5], 3)
        self.assertEqual(visits(3, 1)[-1], 4)
        self.assertEqual(visits(0, 1)[-1], 6)
        self.assertIsNone(first("0" * 100))


if __name__ == "__main__":
    unittest.main()
