from random import Random
from unittest import TestCase

from research.compass_bell.seven_shore import compass_bell_aperture_seven_shore as shore


class ShoreTest(TestCase):
    def test_comparison(self):
        for n in range(7):
            for m in range(7):
                row = shore.prepare(n, m, 5)
                self.assertEqual(shore.decode(shore.ones(row)), row.data)
                self.assertEqual(shore.row(row.data), (
                    (0, 1), -2*n, (1,)+(0,)*(2*n+2*m+2)+(1, 0, 0), (0,),
                ))
                events = list(shore.replay(row, 32))
                first = next((t for t, e in enumerate(events) if e and e.phase), None)
                self.assertEqual(first, 2*m if m <= n else None)
                self.assertTrue(all(e and not e.phase for e in events[:2*min(n, m)]))

    def test_binary(self):
        rng = Random(567)
        seen = set()
        for d in range(7):
            for _ in range(16):
                bits = (1-d % 2,)+tuple(rng.randrange(2) for _ in range(d+4))+(0, 0)
                frame = shore.window(d, bits)
                self.assertEqual(shore.decode(shore.ones(frame)), frame.data)
                self.assertEqual(shore.row(frame.data)[1:3], (-d-d % 2, (1,)*(d % 2)+bits))
                expanded = shore.direct(frame)
                self.assertEqual(expanded, shore.advance(frame, timed=True))
                event = expanded[1]
                seen.add(None if event is None else event.phase)
                self.assertEqual(next(shore.replay(frame, 1, timed=True)), event)
                list(shore.replay(frame, 40))
        self.assertEqual(seen, {None, 0, 1})

    def test_wait(self):
        events = list(shore.replay(shore.prepare(3, 2), 12, timed=True))
        self.assertEqual([p.phase if p else None for p in events],
                         [0, 0, 0, 0, 1, None, None, 1, None, 0, None, 1])
        self.assertEqual(events[4].index, 1141787400001)
        self.assertEqual(events[4].next_appended_digit, 3)
        frame = shore.prepare(50, 44)
        pulses = list(shore.replay(frame, 89))
        self.assertEqual([p.phase for p in pulses], [0]*88+[1])

    def test_margins(self):
        for bits in ((1, 0, 0), (0,)*6, (1, 1, 1, 1, 0, 1)):
            with self.assertRaises(ValueError):
                shore.window(0, bits)
        with self.assertRaises(ValueError):
            shore.prepare(2, 3, 3)
