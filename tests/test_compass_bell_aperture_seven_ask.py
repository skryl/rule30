import itertools
import unittest

from research.compass_bell.seven_ask import compass_bell_aperture_seven_ask as ask


class AskTests(unittest.TestCase):
    def test_literal(self):
        x, y = ask.prepare("00"), ask.prepare("01")
        self.assertEqual(x.k, y.k)
        self.assertEqual([49-i for i, (a, b) in enumerate(zip(x.data, y.data))
                          if a != b], [21, 19, 6])
        west, start, data, right = ask.encode("01")
        self.assertEqual(len(west), 2145)
        self.assertEqual(start, -286*49-4)
        self.assertEqual(len(data)+start, 7)
        self.assertEqual(right, (0,))
        w2, start2, data2, right2 = ask.encode("11")
        self.assertEqual((west, start, right), (w2, start2, right2))
        self.assertEqual([i+start for i, (a, b) in enumerate(zip(data, data2))
                          if a != b], [1])
        _, pulses = ask.words("01")
        long = ask.rewind(pulses, -start+2145)
        self.assertEqual(long[-2145:], west)

    def test_full(self):
        for length in range(5):
            for bits in itertools.product("01", repeat=length):
                word = "".join(bits)
                events = ask.replay(word)
                self.assertEqual(tuple(t for t, p in events if p.phase),
                                 ask.predicted(word))
        for records, slots in (("001", []), ("101", [103]), ("111", []),
                               ("010101", [58, 148, 238])):
            self.assertEqual([t for t, p in ask.replay("0"+records) if p.phase], slots)

    def test_timing(self):
        events = ask.replay("0101", timed=True)
        self.assertTrue(all(p.phase == int(t == 103) for t, p in events))
        self.assertTrue(all(p.index+2**(15*(n+1)) < q.index
                            for n, ((_, p), (_, q)) in enumerate(zip(events, events[1:]))))

    def test_direct(self):
        frame = ask.prepare("11")
        for j in range(30):
            if j in (0, 5, 12, 14, 27):
                small = frame._replace(k=len(frame.data).bit_length())
                self.assertEqual(ask.quay.direct(small, cell=ask.cell),
                                 ask.quay.advance(small, timed=True, cell=ask.cell))
            frame, _, _ = ask.quay.advance(frame, cell=ask.cell)
