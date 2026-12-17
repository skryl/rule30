import unittest

from research.compass_queue.flare_anchor.compass_queue_flare_anchor import install, replay
from research.general.orbits.orbits import sample


class AnchorTests(unittest.TestCase):
    def test_literal(self):
        for w in ("00", "01", "10", "11"):
            row = install(w)
            self.assertEqual((row.start, len(row.data)), (3, 12))
            self.assertEqual((1-row[8], row[3]), tuple(map(int, w)))
            self.assertEqual([j for j in range(3, 15) if row[j] != install("01")[j]],
                             ([3] if w[1] == "0" else [])+([8] if w[0] == "1" else []))

    def test_ordinary(self):
        for w, ticks, alarm in (("00", (0, 1, 2), 5),
                                ("01", (0, 1, 11, 12, 22, 23, 33, 34, 44, 45, 55), None),
                                ("10", (0, 1, 3, 4), 5), ("11", tuple(range(7)), 16)):
            r = replay(w)
            self.assertFalse(r.edits)
            self.assertEqual(tuple(e.tick for e in r.contacts), ticks)
            self.assertEqual(r.first, alarm)
            self.assertEqual(r.clock, replay(w, backend="python").clock)

    def test_both_children(self):
        x = install("01")
        for n in (0, 8, 97):
            t = 11*n
            for a, b in ((False, False), (False, True), (True, False), (True, True)):
                sites = ([3] if not b else [])+([8] if a else [])
                windows = [(t+1, -10, 48), (t+2, -10, 48), (t+60, -10, 48)]
                reference = sample(x, windows)[1]
                changed = sample(x, windows, flips=[(t, s) for s in sites]+
                                 [(t+1, s+1) for s in sites])[1]
                self.assertEqual([i-10 for i, v in enumerate(changed[0]) if reference[0][i] != v],
                                 [s+1 for s in sites])
                self.assertEqual(reference[1:], changed[1:])

    def test_history(self):
        history = "00011011"*18
        for w in ("00", "01", "10", "11"):
            r = replay(w, q=2, history=history)
            self.assertEqual(r.returned, history)
            self.assertEqual(r.first, None if w == "01" else 11*72+1144+(16 if w == "11" else 5))

    def test_vetoed(self):
        for w in ("00", "01", "10", "11"):
            args = dict(q=2, history="1101001001", veto=4)
            a = replay(w, **args)
            b = replay(w, **args, backend="python")
            self.assertEqual(a.contacts, b.contacts)
            self.assertEqual(a.clock, b.clock)
            self.assertEqual(a.edits[0], (2323, 582))
            self.assertEqual(a.contacts[0].tick, 2388)
            self.assertEqual(a.first, None if w == "01" else 3537+11*(w == "11"))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("000")
        with self.assertRaises(ValueError):
            replay("00", history="1")
        with self.assertRaises(ValueError):
            replay("00", veto=-1)
