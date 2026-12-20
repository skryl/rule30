"""Ordinary, independently advanced Rule 30 rows for the period-five layout."""
import unittest

from research.track.spool.track_spool import X, epoch
from research.track.spool.window import (
    ACTIVE, ANCHOR, X_HEAD, X_NEXT, Y_HEAD, Y_NEXT, initial, observe, positions,
    replace, trace,
)


class Window(unittest.TestCase):
    def test_disjoint(self):
        for k in range(9):
            for y in (False, True):
                cursor, optional, stock = positions(k, y)
                sites = [cursor, *(r for s in optional for r in s), *stock]
                self.assertEqual(len(sites), 1 + (48 if y else 16) * 2**k)
                self.assertEqual(len(sites), len(set(sites)))

    def test_common_clock(self):
        self.assertEqual(list(trace("0")), [(0, (X[0], 4)), (367, ("001" + "0"*9, 4)),
                                            (375, ("", 0))])
        stop = list(trace("00"))
        self.assertEqual([t for t, _ in stop], [0, 367, 375, 742, 750])
        self.assertEqual(stop[2][1], (X[0], 4))
        self.assertEqual(stop[-1][1], ("", 0))
        live = list(trace("01", 7))
        self.assertEqual(len(live), 15)
        self.assertEqual(live[-1][1], ("".join(X) * 128, 4))

    def test_alarm(self):
        for code in ("01", "0", "00"):
            row = initial(code)
            for _ in range(750):
                self.assertFalse(row.alarm())
                row = row.run(1)
            self.assertEqual(row.alarm(), code != "01")

    def test_all_controls(self):
        for code, k in (("01", 0), ("00", 0), ("0", 0), ("00", 1)):
            y = initial(code).run(375 * k + 367)
            j = ANCHOR + 250 * k
            for m in range(256):
                out = replace(y, j + 367, m % 16, m // 16).run(8)
                actual = [out[j + 250 + t[i]] for t in (X_HEAD, X_NEXT)
                          for i in (9, 16, 25, 0)]
                self.assertEqual(actual, [(m >> b) & 1 for b in range(8)])
                self.assertEqual(out[j + 250 - 215], (m >> 3) & 1)
                self.assertEqual(out[j + 250 + 2], 0)

    def test_masked_cyclic_tag(self):
        for code in ("01", "00", "0"):
            y = initial(code).run(367)
            for m in range(64):
                changed = replace(y, ANCHOR + 367, 8 | (m % 8), 8 | (m // 8))
                # Use the same frame offsets but request two pairs of Y space.
                before = observe(changed, 1, True, ANCHOR - 250)
                after = observe(changed.run(8), 2, False, ANCHOR - 250)
                self.assertEqual(after, epoch(*before))

    def test_revisit(self):
        row = initial("01").run(375)
        j = ANCHOR + 250
        self.assertEqual(row[j - 80], 1)
        cut = row.set(j - 80, 0).run(367)
        live = row.run(367)
        marks = [j + 367 + Y_NEXT[i] for i in ACTIVE]
        self.assertEqual([live[i] for i in marks], [1] * 4)
        self.assertEqual([cut[i] for i in marks], [0] * 4)
        # Interference in the first pair limits the interpretation of this cut.
        self.assertNotEqual([live[j + 367 + r] for r in Y_HEAD.values()],
                            [cut[j + 367 + r] for r in Y_HEAD.values()])


if __name__ == "__main__":
    unittest.main()
