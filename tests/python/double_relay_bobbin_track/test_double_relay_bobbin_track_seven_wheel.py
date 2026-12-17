import os
import unittest

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import highs
from research.double_relay_bobbin_track.latch_span.double_relay_bobbin_track_latch_span import highs as triples
from research.double_relay_bobbin_track.seven_wheel.double_relay_bobbin_track_seven_wheel import (
    BYPASS, HOP, LABELS, MARK, OPEN, PAIR, ROUND, SLOT, TRIPLE, WIDTHS,
    advance, listen, replay, table, tag, transmit,
)
from research.tag_relay_apex.overview.tag_relay_apex_return import turn


class WheelTests(unittest.TestCase):
    def test_all_phase_pairs(self):
        self.assertEqual(HOP, 10*ROUND)
        self.assertEqual(2*SLOT+MARK, 2112831)
        for code in [TRIPLE]+[(r, s) for r in range(7) for s in range(7)]:
            for phase in range(7):
                mapping = table(code, phase)
                for state, i in enumerate(LABELS):
                    for high in (0, 1):
                        label = OPEN[i][high] if state < 3 else BYPASS[i]
                        final = mapping[label]
                        for _ in range(4):
                            final = turn(1240, final)
                        result = advance(code, phase, state, high)
                        self.assertEqual(final, LABELS[result])
                        if not high or state == 3:
                            self.assertEqual(result, state)

    def test_orders_and_silences(self):
        for r in range(7):
            for s in range(7):
                state = 0
                events = []
                for i in range(100):
                    phase = (i*i+i//7) % 7
                    bit = i % 6 != 1
                    if bit:
                        events.append(phase)
                    state = advance((r, s), phase, state, bit)
                    self.assertEqual(state == 3, (r, s) in zip(events, events[1:]))

    def test_two_clocks_one_table(self):
        for lit in (False, True):
            for word, success in (("00000000000", True), ("00000000001", False)):
                times = tuple(highs("001", word, 1600, literal=lit))
                for shared in (False, True):
                    code = PAIR if shared else (4, 0) if lit else (1, 6)
                    arrivals = (transmit(t, literal=lit, shared=shared, distance=i**3)
                                for i, t in enumerate(times))
                    states = list(listen(arrivals, code))
                    first = next((i for i, _, state in states if state == 3), None)
                    self.assertEqual(first, 47 if success else None)

    def test_three_high_compatibility(self):
        for lit in (False, True):
            times = triples("010", "00000", 600, literal=lit)
            stream = (transmit(t, literal=lit, distance=i) for i, t in enumerate(times))
            self.assertEqual(next(i for i, _, s in listen(stream, TRIPLE) if s == 3), 21)

    def test_boundary(self):
        for dates in ((1,), (-SLOT,), (SLOT, SLOT), (SLOT, 0)):
            with self.assertRaises(ValueError):
                list(listen(dates))
        for args in (dict(literal=True), dict(distance=-1)):
            with self.assertRaises(ValueError):
                transmit(0, **args)
        i = LABELS[0]
        difference = [WIDTHS[i]+k for k, (x, y) in enumerate(zip(tag(i, 0), tag(i, 1))) if x != y]
        self.assertEqual(difference, [40])

    @unittest.skipUnless(os.environ.get("TRACK_WHEEL_FULL"), "two million-tick turns")
    def test_cold_start(self):
        self.assertEqual(replay(True)[1], [(0, 0, "11", False), (4, 1, "11", False),
                                           (1, 3, "00", True)])
        self.assertEqual(replay(False)[1], [(0, 0, "01", False), (4, 0, "01", False),
                                            (1, 0, "01", False)])


if __name__ == "__main__":
    unittest.main()
