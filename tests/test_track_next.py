from itertools import product
import unittest

from research.track.next import track_next as reader
from research.track.stripe import track_stripe as stripe


class NextTests(unittest.TestCase):
    def test_calibration(self):
        row = reader.install("010")
        sender = reader.Sender()
        windows = [(t, row.start+t-63, 64) for t in range(4000)]
        _, data = reader.sample(row, windows, "python")
        for t, raw in enumerate(data):
            p = sender.tick(t, raw[::-1])
            if t and t % 2 == 0:
                a = t//2
                f = a & -a
                self.assertEqual(p, reader.Packet(a//f % 4 == 3, a == f))
                if a != f:
                    d = sender.samples[a]
                    self.assertEqual(d, sender.breaks[2*f])
                    self.assertEqual(d, sender.samples[3*f])
                    m = (d+1)//2
                    self.assertEqual(sender.known[d], data[3*f+m][63-d])
            else:
                self.assertIsNone(p)

    def test_consumes_current_bit(self):
        # Only the initial packet differs. Disagreeing high bits
        # on the next packet cannot change the decision.
        for first, later in product((False, True), repeat=2):
            rx = reader.Receiver(("",))
            self.assertIn(("head", 0, int(first)), rx.tick(reader.Packet(first, False)))
            rx.tick(None)
            events = rx.tick(reader.Packet(later, False))
            self.assertFalse(any(name == "head" for name, _, _ in events))
            self.assertEqual(rx.cells[0].state, "divide" if first else "second")

    def test_opening(self):
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                tape = "".join(bits)
                t0 = stripe.body(tape)+2
                b = int(bits[0])
                r = reader.replay(tape, ("1",), 2*t0-2, "python")
                self.assertEqual(r.heads, [(2*t0-2, 2-t0, b)])
                self.assertEqual(r.captures, [(t0+1, 0, 0, 1-b, b, 3)])

    def test_literal(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = reader.replay(tape, rules, 410, "python", width=2)
                b = reader.replay(tape, rules, 410, "python", literal=True)
                self.assertEqual(a, b)
                c = stripe.replay(tape, rules, 410, "python")
                self.assertEqual((a.opening, a.completions, a.stop),
                                 (c.opening, c.completions, c.stop))
                for k, (g, x, value) in enumerate(c.heads):
                    self.assertEqual(a.heads[k], (g-2*8**k, x, value))

    @unittest.skipUnless(reader.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = reader.replay(word, ("0", "10"), 66000)
            b = reader.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.captures[2], (2504, 2436, 1, 1, 1, 1))
                self.assertEqual(a.heads[2], (4994, -54, 1))
                self.assertEqual(a.stop, 65598)
            else:
                self.assertEqual(a.captures[2], (19784, 19714, 1, 0, 0, 1))
                self.assertEqual(a.heads[2], (39554, -56, 0))
                self.assertIsNone(a.stop)


if __name__ == "__main__":
    unittest.main()
