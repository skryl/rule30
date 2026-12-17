import itertools
import os
import unittest

from research.track_flag.overview.track_flag import (
    FIRST, INVERSE, LABELS, LAST, MARK, OPEN, PICK, SLOT, advance, chart,
    common, enabled, first_possible, header, replay,
)


class TrackFlagTests(unittest.TestCase):
    def test_table(self):
        for listen in (False, True):
            for state, label in enumerate(LABELS):
                for bit in range(2):
                    code = OPEN[label][bit] if state < 3 else 5
                    next_state = advance(state, bit, listen)
                    self.assertEqual(chart(listen)[code], INVERSE[LABELS[next_state]])
                    self.assertNotEqual(state % 2, next_state % 2)
                    self.assertEqual(next_state >= 2, state >= 2 or (listen and bool(bit)))

    def test_literal(self):
        self.assertEqual(len(header(0)), FIRST)
        self.assertEqual([i for i, pair in enumerate(zip(header(0), header(1)))
                          if pair[0] != pair[1]], [34])
        self.assertEqual(len(common()), LAST-FIRST)
        self.assertEqual(common()[8*86:8*87], "01000000")
        self.assertLess(2*SLOT+PICK+17, LAST)

    def test_schedules(self):
        for q in range(4):
            for raw in itertools.product("01", repeat=8):
                expected = next((m for m in range(1, 10, 2)
                                 if "1" in raw[2*q:m:2*q+1]), None)
                known, tick = first_possible(q, raw)
                self.assertEqual(known, expected is not None)
                if known:
                    self.assertEqual(tick, expected*SLOT+MARK)
                else:
                    self.assertGreater(tick, 8*SLOT)
                self.assertEqual([i for i in range(8) if enabled(q, i)],
                                 list(range(2*q, 8, 2*q+1)))

    def test_physical_first(self):
        for bit in range(2):
            self.assertEqual(replay(0, bit, 0)[1:], (str(bit), 1+2*bit))
            self.assertEqual(replay(1, bit, 0)[1:], (str(bit), 1))

    @unittest.skipUnless(os.environ.get("TRACK_FLAG_FULL"), "long native cone replays")
    def test_observed(self):
        self.assertEqual(replay(0, False, 1)[1:], ("01", 2))
        self.assertEqual(first_possible(0, "01"), (True, 3161407))
        for bit in range(2):
            raw = str(bit)+"10"
            self.assertEqual(replay(1, bit, 2)[1:], (raw, 1))
            self.assertEqual(first_possible(1, raw), (False, 7355711))


if __name__ == "__main__":
    unittest.main()
