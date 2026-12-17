import unittest

from research.compass_growth.counter_race_chase import compass_growth_counter_race_chase as chase
from research.compass_growth.counter_race_solo.compass_growth_counter_race_solo import (
    Head, Watch, command, expected, gait, replay, rows, sample_at, taps, tick,
)
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import encode


class TestSolo(unittest.TestCase):
    def test_wait_and_return(self):
        for d in (1, 2, 12, 13, 111, 143, 144, 155, 1563):
            head = command(Head(), "credit")
            y = d+12
            trip = 153+286*(y//13)
            seen = []
            for t in range(trip):
                sample = None
                if head.wants:
                    seen.append((t, head.place))
                    sample = expected(head.dial) ^ int(head.place == d)
                if t >= 9:
                    self.assertGreater(head.place, 0)
                nxt = gait(head, sample)
                self.assertLessEqual(abs(nxt.place-head.place), 1)
                head = nxt
            self.assertEqual(seen, [(10*j-1, j) for j in range(1, d+1)])
            self.assertEqual(head.place, 0)
            self.assertEqual(command(head, "reset"), Head())

    def test_local(self):
        far = Head(7, "scan", 7, 2)
        for action in ("credit", "start", "reset"):
            self.assertEqual(command(far, action), far)
        self.assertEqual(gait(far, 1), gait(far, 0))
        probe = Head(9, "scan", 9, 0)
        self.assertNotEqual(gait(probe, 1), gait(probe, 0))
        with self.assertRaises(ValueError):
            gait(probe)

    def test_identical_every_tick(self):
        for p, x, y in ((1, 0, 3), (1, 4, 1), (0, 0, 0), (1, 1, 13),
                        (0, 0, 17), (0, 0, 26), (0, 0, 123), (1, 1, 265)):
            row = encode(p, x, y)
            a, b = Watch(), chase.Watch()
            for t, (bits, low) in enumerate(rows(row)):
                self.assertEqual(a[:3], b[:3])
                if not a.wait and a.pc[0] in ("stop", "bonus"):
                    break
                self.assertLess(t, 289+286*(x+40*y+2))
                word = taps(bits >> (-2-low))
                a, first = tick(p, a, word, sample_at(a.head, bits, low))
                b, second = chase.tick(p, b, word)
                self.assertEqual(first, second)

    def test_delayed_read(self):
        result = replay(0, 0, 1575)
        turns = [(r.tick, r.distance) for r in result.probes if r.sample != r.expected]
        self.assertEqual(turns, [(16208, 1563), (36723, 111)])
        self.assertEqual(len(result.probes), 1674)
        self.assertEqual((result.pc, result.tick, result.first), (("bonus",), 38914, None))
        self.assertEqual(len(result.events), 2106)

    def test_detector(self):
        for p, x, y, lead in ((1, 0, 3, 22), (0, 1, 123, 33), (2, 2, 67, 8)):
            result = replay(p, x, y)
            self.assertEqual(result.first, result.tick+lead)
        self.assertEqual(replay(0, 0, 67, full=True), replay(0, 0, 67))

    def test_one_bit_retimes_the_quotient(self):
        # Flip only the moving probe site, then continue the CA normally.
        k, d = 123, 111
        reference = replay(0, 0, k)
        changed = Watch()
        decisions = []
        first = None
        for t, (bits, low) in enumerate(rows(encode(0, 0, 136), flip=(1688, 5-d))):
            word = bits >> (-2-low)
            if first is None and word & 15 == 12:
                first = t
            if t == 1688:
                self.assertEqual(changed.head, Head(d, "scan", d, 0))
            nxt, order = tick(0, changed, taps(word), sample_at(changed.head, bits, low))
            if order is not None:
                decisions.append((t, changed.pc, order))
            changed = nxt
            if t == 3306:
                break
        self.assertEqual(decisions, [(e.tick, e.pc, e.order) for e in reference.events
                                     if e.tick <= 3306])
        self.assertEqual(decisions[-1][2].pc, ("tune", True, 7))
        # This is an off-image diagnostic, with no raw alarm guarantee.
        self.assertEqual(first, 1798)
