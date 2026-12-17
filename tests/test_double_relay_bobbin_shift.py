import unittest

from research.double_relay.bobbin_shift import double_relay_bobbin_shift as shift


class ShiftTests(unittest.TestCase):
    def test_literal(self):
        self.assertEqual(shift.TABLE, (
            "100010001000", "1000", "0010000000100000", "00010000",
            "", "1000", "0010000000100000", "0101000000100000"))
        for x in range(7):
            for y in (0, 1, 4):
                rows = shift.replay(x, y, 6)
                for k, row in enumerate(rows):
                    self.assertEqual(row.bank-row.reused, 9+16*row.state.y)
                    self.assertEqual(row.state.y >> k, y)
                    self.assertLess(row.generated, row.reused)
                    for i in range(k):
                        self.assertEqual(rows[i].state.x % 2,
                                         row.state.y >> (k-1-i) & 1)

    def test_single_edit(self):
        for x in range(6):
            for k in (0, 1, 2):
                a, b = shift.edited(x, 1, k, 3)
                self.assertNotEqual(a.y >> 3 & 1, b.y >> 3 & 1)

    def test_decisions(self):
        m = 6
        traces = set()
        for x in range(1, (1 << m)+1):
            s = shift.State(x, 5)
            for _ in range(m):
                s = s.turn()
            traces.add(s.y % (1 << m))
        self.assertEqual(traces, set(range(1 << m)))
