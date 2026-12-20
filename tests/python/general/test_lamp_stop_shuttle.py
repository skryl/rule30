"""A mixed-word halt signal on one eight-appendant source."""
import unittest

from research.general.lamp_stop import shuttle
from research.general.rule30.rule30 import words


class LampStopShuttle(unittest.TestCase):
    def test_distinct_pins(self):
        for row in shuttle.PINS:
            self.assertNotIn(186, row)
            self.assertEqual(len(row), len(set(row)))
            self.assertTrue(all(0 <= i < 206 for i in row))
        self.assertEqual(len(set(shuttle.LATE)), 32)

    def test_all_short_words(self):
        for w in words(3):
            r = shuttle.replay(w, periods=2)
            self.assertEqual(len(r.trace[0][0]), 16*(len(w)+1))
            self.assertEqual(r.packets, 16*len(w)+17)
            self.assertEqual(bool(r.hits), w.count("0") % 2 == 1)
            self.assertEqual(bool(r.changed), not r.hits)

    def test_arbitrary_mark_replacement(self):
        for e in (0, 1):
            for a, b in (("1010", "0101"), ("1110", "1010"), ("00", "11"), ("0", "0")):
                edits = shuttle.reroute(a, b, e)
                self.assertEqual(len(edits), sum(x != y for x, y in zip(a, b)))
                self.assertEqual(len(set(edits)), len(edits))

    def test_mixed(self):
        alive = shuttle.replay("01011")
        halt = shuttle.replay("00101")
        self.assertEqual([len(x) for x, _ in alive.trace], [96, 80, 360, 160])
        self.assertEqual([len(x) for x, _ in halt.trace], [96, 72, 324, 128])
        self.assertEqual(alive.empty, None)
        self.assertEqual(halt.empty, 15)
        self.assertEqual(halt.hits, (20973, 20990, 21007))
        self.assertEqual(alive.changed, halt.hits)
        self.assertEqual((alive.hits, halt.changed), ((), ()))
        self.assertEqual((alive.gate, halt.gate), ("001", "000"))


if __name__ == "__main__":
    unittest.main()
