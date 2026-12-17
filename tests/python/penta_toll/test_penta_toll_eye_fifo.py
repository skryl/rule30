from unittest import TestCase

from research.penta.counter.penta_counter import TRANSFER, encode
from research.penta.pitch.penta_pitch import Pitch
from research.penta_toll.eye_fifo.penta_toll_eye_fifo import irregular, service, target
from research.penta.triad.penta_triad import base, pass_once, visit


class OrderTests(TestCase):
    def schedule(self, machine, x, y, steps, pace):
        events = list(service(machine, 0, x, y, steps, pacing=pace))
        observed = [(e.token, e.q, tuple(machine.label[k % machine.R] for k in e.sent),
                     e.alarm is not None) for e in events]
        expected, phase, word = [], False, base(encode(0, x, y))
        while len(expected) < steps:
            q = phase
            for token in word:
                q, out, high = visit(machine.p, q, token)
                expected.append((token, q, tuple(t for t in out if t is not None), high))
            phase, word, _ = pass_once(machine.p, phase, word)
            self.assertTrue(word)
        self.assertEqual(observed, expected[:steps])
        seed = len(base(encode(0, x, y)))
        emitted, last = [None]*seed, 0
        for i, e in enumerate(events):
            self.assertLess(last, e.slot)
            self.assertEqual(emitted[i], e.source)
            emitted.extend(e.sent)
            self.assertEqual(e.pending, len(emitted)-1-i)
            last = e.slot
        return events

    def test_variable_delivery(self):
        machine = Pitch(TRANSFER)
        for x, y in [(0, 1), (1, 0), (2, 2)]:
            a = self.schedule(machine, x, y, 350, None)
            b = self.schedule(machine, x, y, 350, irregular)
            c = self.schedule(machine, x, y, 350, lambda i: (1 << i, i % 5))
            self.assertEqual([e.token for e in a], [e.token for e in b])
            self.assertEqual([e.q for e in a], [e.q for e in c])
            self.assertTrue(any(e.alarm for e in b))
            self.assertLess(a[-1].slot, b[-1].slot)
            self.assertLess(b[-1].slot, c[-1].slot)

    def test_unbounded_queue(self):
        machine = Pitch((("incX", 0),))
        run = self.schedule(machine, 0, 0, 2000, None)
        self.assertGreater(run[-1].pending, 100)
        self.assertFalse(any(e.alarm for e in run))

    def test_bad_alias(self):
        with self.assertRaises(ValueError):
            target(Pitch(TRANSFER), 0, 0, 0, 5)
