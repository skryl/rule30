"""Physical replays and independent finite checks for the Quick feedback loop."""
import unittest

from research.general.lamp_loop import lamp_loop as loop
from research.general.lamp_loop import loop_ranks as ranks


def advance(x, start, length):
    for t in range(start, start+length):
        x = loop.evolve(t, x)
    return x


class TestLampLoop(unittest.TestCase):
    def test_empty_payload(self):
        first = loop.trial(3, 0, "python")
        second = loop.trial(3, 5, "python")
        self.assertEqual((first.command, first.sensitive, first.changed), (1, (4,), (5,)))
        self.assertEqual((second.command, second.sensitive, second.changed), (0, (3,), (4,)))
        for event in first, second:
            self.assertEqual(len(event.outcomes), 4)
            for a, b, hit, date in event.outcomes:
                self.assertEqual(hit, not a and b == event.command)
                self.assertEqual(date, 33 if hit else 25)
            self.assertNotEqual(*event.fields)

    def test_every_tick(self):
        for word in (0, 3, 7, 19, 115, (1 << 80) + 27):
            events = loop.replay(word, 250, "python")
            starts = loop.cycles(events)
            for i in range(len(events)-177):
                self.assertTrue(any(i <= j <= i+175 for j in starts))
                self.assertTrue(any(e.short and not e.hit for e in events[i:i+26]))
                for bit, count in ((0, 37), (1, 33)):
                    self.assertTrue(any(e.short and e.command == bit for e in events[i:i+count]))

    def test_selector_tables(self):
        # Enumerate all permitted current operands, all seven-bit addresses
        # and the four independent settings. Reconstruct the physical gate.
        for pair in range(3):
            for address in range(128):
                x = (pair << 2) | (address << 5)
                polarity = loop.selector(x)
                for a in (0, 1):
                    for b in (0, 1):
                        u = x | (a << 1) | (b << 4)
                        self.assertEqual(loop.selector(u), polarity)
                        self.assertEqual(advance(u, 1, 6) & 3, 2)
                        y = advance(u, 1, 7)
                        self.assertEqual(y & 3, 3)
                        self.assertEqual(loop.source(y) == 0, not a and polarity == b)
                        self.assertEqual(advance(y, 0, 8) & 1, int(a or polarity != b))
        with self.assertRaises(ValueError):
            loop.selector(12)

    def test_generated_pair(self):
        count = 0
        for x in range(8192):
            if x & 7 not in (0, 3, 7):
                continue
            y = advance(x, 0, 8)
            if loop.source(y) != 0:
                continue
            count += 1
            self.assertEqual(advance(x ^ 1, 0, 7) & 1, 0)
            self.assertEqual(advance(x ^ 1, 0, 8) & 31, 11)
            if x & 1:
                self.assertTrue(any(z & 1 and z & 31 != 19
                                    for z in (advance(x ^ i, 0, 8) for i in (4, 8))))
                self.assertNotEqual((x ^ y) & 28, 0)
                for i in (4, 8, 16):
                    if (x ^ y) & i:
                        self.assertEqual(advance(y ^ i, 0, 8) & 3, 3)
        self.assertEqual(count, 619)

    def test_write(self):
        for east in range(32):
            if east & 3:
                for b in (0, 1):
                    v = (east << 3) | 5 | (b << 1)
                    self.assertEqual(advance(v, 4, 4) >> 3 & 1, b ^ loop.key(v))
        for x in range(512):
            if loop.source(x) is not None:
                v = advance(x, 0, 4)
                self.assertEqual(v & 5, 5)
                self.assertTrue(v & 24)
                self.assertEqual(v >> 1 & 1, loop.source(x))

    def test_recovery(self):
        self.assertEqual(loop.transfer_test(115, 0, "python"), ("0100", "0101"))
        self.assertEqual(loop.transfer_test(11, 0, "python"), ("0010", "0000"))
        for v in range(0, 32768, 8):
            for tick in (3, 5):
                self.assertEqual(advance(v, 0, tick) & 1, v >> 3 & 1)
            left, right = (advance(w, 0, 9) >> 2 & 15 for w in (v, v ^ 8))
            self.assertNotEqual(left, right)

    def test_bounds(self):
        for kind, limit in enumerate((36, 32, 25)):
            trees = ranks.stored(kind)
            self.assertEqual(ranks.verify(kind, trees), limit)
            self.assertEqual(ranks.generate(kind), trees)
            with self.assertRaises(ValueError):
                ranks.verify(kind, [1, *trees[1:]])

    def test_outside_hypotheses(self):
        for operation in (lambda: loop.replay(3, 0), lambda: loop.replay(1, 10),
                          lambda: loop.trial(3, 1), lambda: loop.transfer_test(3, 0)):
            with self.assertRaises(ValueError):
                operation()


if __name__ == "__main__":
    unittest.main()
