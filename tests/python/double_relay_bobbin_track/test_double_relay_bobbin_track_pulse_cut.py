import unittest

from research.double_relay_bobbin_track.pulse_cut.double_relay_bobbin_track_pulse_cut import bound, certificate, successors
from research.forward_loom.b75_pulse.forward_loom_b75_pulse import VALID


def literal(x, width):
    """Enumerate all 256 eastern histories and update unpacked cells."""
    ans = set()
    for bits in range(256):
        row = [(x >> i) & 1 for i in range(width)]
        for k in range(8):
            padded = [int(k != 7), *row, (bits >> k) & 1]
            row = [a ^ (b | c) for a, b, c in zip(padded, padded[1:], padded[2:])]
        ans.add(sum(b << i for i, b in enumerate(row)))
    return ans


class WindowTests(unittest.TestCase):
    def test_one_round(self):
        for x in VALID:
            self.assertEqual(successors(x, 5), literal(x, 5))
        for width in (17, 56):
            for x in (19, (1 << width) - 1, (1 << (width - 1)) + 3):
                self.assertEqual(successors(x, width), literal(x, width))

    def test_law_of_b75_packet(self):
        self.assertEqual(successors(19, 5), {0, 16, 24})
        for x in VALID:
            self.assertTrue(successors(x, 5) <= set(VALID))

    def test_pruning(self):
        rows = list(certificate())
        self.assertEqual([i.width for i in rows], list(range(5, 57)))
        self.assertEqual(sum(i.candidates for i in rows), 62303)
        self.assertEqual(sum(i.edges for i in rows), 226618)
        self.assertEqual(sum(i.left for i in rows), 334)
        self.assertEqual(sum(i.right for i in rows), 244)
        self.assertEqual(rows[-2].survivors, 18)
        self.assertEqual(rows[-1].survivors, 0)
        self.assertEqual(bound(rows), 579)
        with self.assertRaises(ValueError):
            bound(rows[:-1])


if __name__ == "__main__":
    unittest.main()
