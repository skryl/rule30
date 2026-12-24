import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.beacon.queue_dial_beacon import seed
from research.queue_dial.kite.queue_dial_kite import Relay, Startup, Visit, replay


class Kite(unittest.TestCase):
    def test_literal_relay(self):
        # Recompute each lane with scalar rules in a small ordinary cone.
        # No information from the packed color counters enters this check.
        steps = 50
        for w in ("", "0", "1", "01"):
            x = seed(w)
            rows = list(x.cone(-steps-1, 2*steps, steps))
            relay = Relay()
            seen, written, counts, reports = set(), set(), {}, {}
            for t in range(steps+1):
                row = rows[t]
                bits = sum(b << (t+steps+1-i) for i, b in enumerate(row[:t+steps+2]))
                relay.advance(bits)
                updates = set()
                for s in range(t+1):
                    for side in (0, 1):
                        site = 2*s-t-side
                        raw = row[site+steps+1]
                        ray = t-site
                        count = counts.get(s, 0)
                        if s not in seen:
                            if raw:
                                seen.add(s)
                        elif s not in reports and raw != (1-side):
                            reports[s] = count
                            updates.add(ray)
                        counts[s] = (count+(ray in written)) % 3
                    self.assertEqual(relay.packet(2*(t-s)), reports.get(s))
                written |= updates

    def test_chase_contact(self):
        for d in range(65):
            marker = Startup()
            for _ in range(d):
                marker.ordinary()
            marker.trigger()
            for _ in range(6*d):
                self.assertFalse(marker.placed)
                marker.ordinary()
            self.assertTrue(marker.placed)
            self.assertEqual(marker.position, d)

    def test_all_small_words(self):
        p = Program(("",))
        for w in words(2):
            _, _, visits, _ = replay(p, w, 1600, stride=31)
            self.assertEqual([v.answer for v in visits], [*w, "halt"])

    def test_every_row_through_generated_low(self):
        _, at, visits, count = replay(Program(("0",)), "1", 1600)
        self.assertEqual(at, 4)
        self.assertEqual(visits, [Visit(28, "1"), Visit(352, "0"), Visit(1504, "halt")])
        self.assertEqual(count, 1505)

    def test_generated_low_and_high(self):
        _, _, visits, _ = replay(Program(("01", "", "")), "1", 12500, stride=127)
        self.assertEqual(visits, [Visit(28, "1"), Visit(2656, "0"),
                                  Visit(3808, "1"), Visit(12256, "halt")])

    def test_stop_before_setup(self):
        _, d, entries, _ = replay(Program(("1",)), "10", 20)
        self.assertIsNone(d)
        self.assertEqual(entries, [])
