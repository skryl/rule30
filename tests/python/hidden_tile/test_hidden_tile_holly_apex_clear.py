import os
from pathlib import Path
import unittest

from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import certificates, local, replay


class ClearTests(unittest.TestCase):
    def test_certificates(self):
        lean = (Path(__file__).resolve().parents[3] / "Rule30" /
                "HiddenTileHollyApexClearCode.lean").read_text()
        widths = []
        for i in range(16):
            n, first, second = certificates(i)
            widths.append(n)
            self.assertIn(f"private def first{i} := {hex(first)}\n", lean)
            if second is not None:
                self.assertIn(f"private def second{i} := {hex(second)}\n", lean)
        self.assertIn(str(widths)+"[i.val]!", lean)

    def test_one_forced_low(self):
        for right in ("0", "1", "110010"):
            changed = set()
            high = set()
            for i in range(16):
                pin, before, after = local(i, right=right)
                if pin:
                    high.add(before)
                if before != after:
                    changed.add((before, after))
            self.assertEqual(changed, {(5, 3)})
            self.assertEqual(high, {0, 1, 4, 5, 14, 15})

    @unittest.skipUnless(os.getenv("APEX_CLEAR_FULL"), "long exact light cones")
    def test_two_physical_interruptions(self):
        self.assertEqual(replay(0, dropped=False)[1], [0, 15, 15, 15])
        self.assertEqual(replay(0, dropped=True)[1], [0, 13, 13, 15])
        for loss in (False, True):
            self.assertEqual(replay(4, dropped=loss)[1], [4, 3, 2, 1])


if __name__ == "__main__":
    unittest.main()
