import os
import unittest

from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import (
    BYPASS, LABELS, MARK, OPEN, PERIOD, SLOT, WIDTHS, advance,
    certificates, landing, offset, replay, tag, turn,
)
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST
from research.tag_relay_apex.overview.tag_relay_apex_return import period, turn as spin


class DiagonalTests(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(len(list(certificates())), 11)
        self.assertEqual(tuple(map(offset, OPEN)), (2, 24, 35))
        self.assertEqual(PERIOD + FULL_COST + 4*period(1240), SLOT)
        self.assertEqual(MARK, 15679)

    def test_common_eastern_pin(self):
        for i in LABELS:
            low, high = tag(i, False), tag(i, True)
            sites = [WIDTHS[i]+k for k, (a, b) in enumerate(zip(low, high)) if a != b]
            self.assertEqual(sites, [40])
            self.assertEqual(low[-12:], tag(5, False)[-12:])
            self.assertEqual(high[-12:], tag(5, True)[-12:])

    def test_physical_pairs(self):
        for s, i in enumerate(LABELS):
            for high in (0, 1):
                _, contacts, pair, label, _ = turn(s, high)
                if s < 3:
                    self.assertEqual(int(contacts[s]), high)
                    self.assertEqual(pair, ("01", "11")[high])
                    self.assertEqual(label, OPEN[i][high])
                else:
                    self.assertEqual((pair, label), ("00", 5))

    def test_extra_bypass(self):
        for east in ("", "001", "11010"):
            self.assertEqual(replay(8, east)[2], BYPASS[8])

    def test_tables(self):
        for p in range(35):
            for variant in (False, True):
                table = landing(p, variant)
                for s, i in enumerate(LABELS):
                    for b in (0, 1):
                        label = OPEN[i][b] if s < 3 else BYPASS[i]
                        end = table[label]
                        for _ in range(4):
                            end = spin(1240, end)
                        self.assertEqual(end, LABELS[advance(p, s, b, variant)])
        self.assertEqual(advance(23, 2, 1), 0)
        self.assertEqual(advance(23, 2, 1, True), 2)

    @unittest.skipUnless(os.environ.get("B75_DIAGONAL_FULL"), "full light cones")
    def test_full(self):
        for p, s, variant in ((26, 0, False), (26, 1, False), (26, 2, False),
                              (26, 3, False), (23, 2, True)):
            for b in (0, 1):
                result = turn(s, b, p, full=True, stutter=variant)
                self.assertEqual(result[-1], advance(p, s, b, variant))


if __name__ == "__main__":
    unittest.main()
