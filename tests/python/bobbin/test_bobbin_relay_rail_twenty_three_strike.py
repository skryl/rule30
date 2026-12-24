"""Steering, masking and downstream writes on exact Rule 30 cones."""
import unittest

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike import (
    LOOKUP, REFERENCE, alarm, board, command, first_writes, label, patch,
    replay, trace,
)


class TestStrike(unittest.TestCase):
    def test_labels(self):
        self.assertEqual(len(LOOKUP), 46)
        for n, v in enumerate(REFERENCE):
            self.assertEqual(label(v), n)
            self.assertFalse(alarm(v))
            self.assertEqual(command(v), command(REFERENCE[n % 23]))
            for pair in range(4):
                w = v & ~3 | pair
                self.assertEqual(label(w), n)
                self.assertEqual(alarm(w), command(w) != command(v))

    def test_no_appointment(self):
        data = "01001101"
        self.assertFalse(replay(board(data), 3200)[1])
        visits = replay(patch(0, data), 3200)[1]
        self.assertEqual([h.tick for h in visits],
                         [217, 538, 845, 1152, 1492, 1819, 2141, 2455, 2810, 3125])
        self.assertEqual("".join(str(h.digit) for h in visits), data+"00")
        for i, h in enumerate(visits):
            self.assertEqual(h.site, h.tick-5-372*i)

    def test_variants(self):
        for k in [0, 1]:
            seen = {}
            for n in range(8):
                data = f"{n:03b}"
                row = patch(k, data)
                visits = replay(row, 1600)[1]
                times = first_writes(row, 3, 1600)[1]
                self.assertGreaterEqual(len(visits), 3)
                for i, t in enumerate(times):
                    h = visits[i]
                    self.assertEqual(h.digit, int(data[i]))
                    self.assertGreater(h.tick, 23*k+186*i)
                    if i:
                        self.assertGreaterEqual(h.tick-visits[i-1].tick, 186)
                    self.assertIsNotNone(t)
                    self.assertLessEqual(h.tick, t)
                    self.assertEqual(h.tick == t, bool(h.changes[0]))
                    sig = (h.tick, command(h.view), t)
                    self.assertEqual(seen.setdefault(data[:i], sig), sig)

    def test_masked_contact(self):
        a, b = patch(0, "100"), patch(0, "110")
        u, v = (replay(row, 540)[1][1] for row in (a, b))
        self.assertEqual((u.tick, v.tick), (529, 529))
        self.assertEqual((u.changes, v.changes), ((0, 0), (0, 1)))
        for row in (a, b):
            self.assertEqual(first_writes(row, 2, 530)[1], [217, 530])

    def test_scalar(self):
        row = patch(0, "11")
        self.assertEqual([h.tick for h in replay(row, 220, "python")[1]], [217])
        self.assertEqual(first_writes(row, 1, 216, "python")[1], [None])
        with self.assertRaises(ValueError):
            list(trace(row, -1))


if __name__ == "__main__":
    unittest.main()
